#!/usr/bin/env python3
"""Standalone verification suite for:
  'Modular Crossed-Product Dressing, Horizon Shear Recurrence,
   and Polarized Krylov Probes of Discrete Black-Hole Horizons'

Global normalization convention (used uniformly across all sections):
  l_P^2 = G * hbar = 1, bare entropy-normalized area x_hat = A_hat / 4
  with spacing Delta x = alpha_A / 4 = 2 * pi * delta (delta = alpha_A / (8*pi)),
  dimensionless Araki-Woods modular Hamiltonian K_N = -ln(rho_N),
  total entropy-normalized generator q_hat_N = x_hat + K_N, and
  physical boost generator H_B^(N) = q_hat_N / (2*pi) = x_hat/(2*pi) + K_N/(2*pi)
  (KMS periodicity beta = 2*pi, matching F_1(eta) = sech^2(eta/2)).

Run under strict warning-free execution:

    python3 -B -W error verify_paper.py

Dependencies: Python 3.10+, NumPy, SciPy (pure CPU, runtime ~1-2 s).
"""

from __future__ import annotations

import math
import time
from typing import Dict, List, Sequence, Tuple

import numpy as np
from scipy import integrate, optimize, sparse
from scipy.linalg import eigh, eigvalsh, expm
from scipy.spatial import ConvexHull


CHECK_COUNT = 0


def check(cond: bool, label: str, detail: str = "") -> None:
    global CHECK_COUNT
    if not cond:
        raise AssertionError(f"FAILED [{label}]: {detail}")
    CHECK_COUNT += 1


# ==============================================================================
# SPECTRAL DENSITIES & DOUBLE-REORTHOGONALIZED LANCZOS ENGINE
# ==============================================================================

def continuum_p1(omega: np.ndarray) -> np.ndarray:
    """Continuum linear-shear boost spectral density p_1(w) = 2w / sinh(pi w)."""
    w = np.asarray(omega, dtype=np.float64)
    out = np.empty_like(w)
    small = np.abs(w) < 1e-7
    ws = w[small]
    out[small] = (2.0 / math.pi) * (
        1.0 - (math.pi * ws) ** 2 / 6.0 + 7.0 * (math.pi * ws) ** 4 / 360.0
    )
    nz = ~small
    wnz = w[nz]
    out[nz] = np.where(np.abs(wnz) > 100.0, 0.0, 2.0 * wnz / np.sinh(math.pi * wnz))
    return out


def continuum_p2(omega: np.ndarray) -> np.ndarray:
    """Continuum quadratic focusing density p_2(w) = (2/3)(1 + w^2) p_1(w)."""
    w = np.asarray(omega, dtype=np.float64)
    return (2.0 / 3.0) * (1.0 + w * w) * continuum_p1(w)


def collapse_spectrum(
    freqs: np.ndarray, weights: np.ndarray, tol: float = 1e-12
) -> Tuple[np.ndarray, np.ndarray]:
    """Merge degenerate frequencies within tol and normalize weights to sum to 1."""
    f = np.asarray(freqs, dtype=np.float64)
    w = np.asarray(weights, dtype=np.float64)
    order = np.argsort(f)
    fs, ws = f[order], w[order]
    if len(fs) == 0:
        return fs, ws
    breaks = np.where(np.diff(fs) > tol)[0] + 1
    starts = np.concatenate(([0], breaks))
    w_out = np.add.reduceat(ws, starts)
    f_out = np.add.reduceat(fs * ws, starts) / np.maximum(w_out, 1e-300)
    pos = w_out > 0.0
    f_out, w_out = f_out[pos], w_out[pos]
    return f_out, w_out / float(np.sum(w_out))


def lanczos_from_spectrum(
    freqs: np.ndarray, weights: np.ndarray, max_steps: int | None = None
) -> Dict[str, object]:
    """Exact double-reorthogonalized Lanczos for L = diag(freqs), v_0 = sqrt(weights)."""
    f = np.asarray(freqs, dtype=np.float64)
    w = np.asarray(weights, dtype=np.float64)
    mask = w > 0.0
    f, w = f[mask], w[mask]
    w = w / float(np.sum(w))
    m = len(f)
    K = m if max_steps is None else min(m, max_steps)

    Q = np.zeros((m, K), dtype=np.float64)
    a = np.zeros(K, dtype=np.float64)
    b = np.zeros(max(K - 1, 0), dtype=np.float64)
    v0 = np.sqrt(w)
    v0 /= np.linalg.norm(v0)
    Q[:, 0] = v0
    actual_K = 1

    for n in range(K):
        r = f * Q[:, n]
        a[n] = float(np.dot(Q[:, n], r))
        if n == K - 1:
            break
        r = r - a[n] * Q[:, n] - (b[n - 1] * Q[:, n - 1] if n > 0 else 0.0)
        for _ in range(2):
            r -= Q[:, : n + 1] @ (Q[:, : n + 1].T @ r)
        bn = float(np.linalg.norm(r))
        if bn < 1e-13:
            break
        b[n] = bn
        Q[:, n + 1] = r / bn
        actual_K = n + 2

    Qk = Q[:, :actual_K]
    ak = a[:actual_K]
    bk = b[: actual_K - 1]
    orth_err = float(np.max(np.abs(Qk.T @ Qk - np.eye(actual_K))))
    T_mat = Qk.T @ (f[:, None] * Qk)
    T_exact = np.diag(ak) + np.diag(bk, 1) + np.diag(bk, -1)
    tridiag_err = float(np.max(np.abs(T_mat - T_exact)))
    return {
        "freqs": f,
        "weights": w,
        "a": ak,
        "b": bk,
        "Q": Qk,
        "D_K": actual_K,
        "orth_err": orth_err,
        "tridiag_err": tridiag_err,
    }


def krylov_evolution(
    lanc: Dict[str, object], etas: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, float, float]:
    """Compute exact return amplitude F(eta), Krylov complexity C_K(eta),
    normalization error, and final-rung tail probability at the endpoint."""
    f = lanc["freqs"]
    w = lanc["weights"]
    Q = lanc["Q"]
    psi = np.sqrt(w)[:, None] * np.exp(1j * f[:, None] * etas[None, :])
    phi = Q.T @ psi
    F = phi[0, :]
    probs = np.abs(phi) ** 2
    norm_err = float(np.max(np.abs(np.sum(probs, axis=0) - 1.0)))
    tail_prob = float(probs[-1, -1])
    ns = np.arange(Q.shape[1], dtype=np.float64)[:, None]
    CK = np.sum(ns * probs, axis=0)
    return F, CK, norm_err, tail_prob


def quadratic_focusing_lanczos(
    freqs: np.ndarray, weights: np.ndarray, max_steps: int = 160, tol: float = 1e-11
) -> Dict[str, object]:
    """Exact discrete self-convolution Lanczos for the quadratic focusing source F_2 = F_1^2.
    Uses exact linear convolution on uniform lattices and exact upper-triangular pair
    summation on all non-uniform spectra (zero continuum fallback)."""
    f = np.asarray(freqs, dtype=np.float64)
    w = np.asarray(weights, dtype=np.float64)
    w = w / float(np.sum(w))
    if len(f) >= 3:
        diffs = np.diff(f)
        if float(np.max(np.abs(diffs - diffs[0]))) < 1e-11:
            df = float(diffs[0])
            w_conv = np.convolve(w, w)
            f_conv = (2.0 * f[0]) + np.arange(len(w_conv), dtype=np.float64) * df
            fc, wc = collapse_spectrum(f_conv, w_conv, tol=tol)
            return lanczos_from_spectrum(fc, wc, max_steps=min(len(fc), max_steps))
    i_idx, j_idx = np.triu_indices(len(f))
    f_sum = f[i_idx] + f[j_idx]
    w_prod = w[i_idx] * w[j_idx] * np.where(i_idx == j_idx, 1.0, 2.0)
    fc, wc = collapse_spectrum(f_sum, w_prod, tol=tol)
    return lanczos_from_spectrum(fc, wc, max_steps=min(len(fc), min(max_steps, 120)))


# ==============================================================================
# SECTION II VERIFICATION — UNIFIED BETA=2*PI CROSSED-PRODUCT BOOST FLOW
# ==============================================================================

def _g_tilde_packet(nu: float, w: float = 1.0) -> float:
    z = w * nu
    az = abs(z)
    if az < 1e-8:
        return 1.0 - (z * z) * (1.0 / 6.0 - 1.0 / (math.pi * math.pi))
    if abs(az - math.pi) < 1e-8:
        return 0.5
    return (math.pi * math.pi * math.sin(z)) / (z * (math.pi * math.pi - z * z))


def semiclassical_witness(T: float, w: float = 1.0) -> Dict[str, float]:
    G0, _ = integrate.quad(
        lambda nu: (nu * (_g_tilde_packet(nu, w) ** 2)) / math.sinh(math.pi * nu),
        1e-12, 30.0, limit=400, epsabs=1e-13, epsrel=1e-13,
    )
    GT, _ = integrate.quad(
        lambda nu: (nu * (_g_tilde_packet(nu, w) ** 2) * math.cos(nu * T))
        / math.sinh(math.pi * nu),
        1e-12, 30.0, limit=500, epsabs=1e-13, epsrel=1e-13,
    )
    Vw, _ = integrate.quad(
        lambda nu: (nu * (_g_tilde_packet(nu, w) ** 2)) / math.tanh(math.pi * nu),
        1e-12, 200.0, limit=600, epsabs=1e-12, epsrel=1e-12,
    )
    O0 = math.exp(-1.0) * math.sinh(G0 / Vw)
    OT = math.exp(-1.0) * math.sinh(GT / Vw)
    Dw = O0 - OT
    return {
        "T": T,
        "G0": float(G0),
        "GT": float(GT),
        "Vw": float(Vw),
        "O0": float(O0),
        "OT": float(OT),
        "Dw": float(Dw),
        "E_crit": float(Dw / (2.0 * abs(T))),
    }


def semiclassical_witness_curve(etas: np.ndarray, Vw: float, w: float = 1.0) -> np.ndarray:
    """Evaluate Zhang-Liu semiclassical sine witness O_sc(eta) = e^{-1} sinh(G_w(eta)/V_w)."""
    # High-accuracy composite Gauss-Legendre on [0, 28] (sinh(28*pi) > 1e38)
    n_pts = 200
    nodes, weights = np.polynomial.legendre.leggauss(n_pts)
    nus = 14.0 * (nodes + 1.0)
    dnu = 14.0 * weights
    gt2 = np.array([_g_tilde_packet(float(v), w) ** 2 for v in nus])
    base = (nus * gt2 / np.sinh(math.pi * nus)) * dnu
    Gs = base @ np.cos(np.outer(nus, etas))
    return math.exp(-1.0) * np.sinh(Gs / Vw)


def dressed_sine_closed_form(
    lambdas: np.ndarray, thetas: np.ndarray, etas: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact two-sided KMS correlation under physical boost H_B^(N) = (x_hat + K_N)/(2*pi):
      alpha_eta(B) = exp(i * (eta/(2*pi)) * (x_hat + K_N)) B exp(-i * (eta/(2*pi)) * (x_hat + K_N)).
    Returns (F_sine(eta), F_Weyl(eta), C_sine(eta)).
    """
    lam = np.asarray(lambdas, dtype=np.float64)[:, None]
    th = np.asarray(thetas, dtype=np.float64)[:, None]
    et = np.asarray(etas, dtype=np.float64)[None, :]
    c2 = np.cos(th) ** 2
    s2_sech = (np.sin(th) ** 2) / np.cosh(lam)
    cos_mod = np.cos((lam * et) / math.pi)
    p_plus = np.prod(c2 + s2_sech * cos_mod, axis=0)
    p_minus = np.prod(c2 - s2_sech * cos_mod, axis=0)
    p_plus_0 = float(np.prod(c2[:, 0] + s2_sech[:, 0]))
    p_minus_0 = float(np.prod(c2[:, 0] - s2_sech[:, 0]))
    C_sine = 0.5 * (p_plus - p_minus)
    C_sine_0 = 0.5 * (p_plus_0 - p_minus_0)
    return C_sine / C_sine_0, p_plus / p_plus_0, C_sine


def make_modular_weights(kind: str, N: int) -> np.ndarray:
    """Modular weight sequences (in dimensionless K_N = -ln rho_N units).

    All bounded sequences satisfy sum_j min(p_{0,j}, p_{1,j}) = inf as N -> inf:
      - rat_pi_over_3 : Type III_{exp(-2*pi/3)} commensurate with delta=1 (period 3T = 6*pi).
      - irr_sqrt2     : Two-weight Type III_1 (0.85, 0.85*sqrt(2)); exercises r_- branch at T=2*pi.
      - irr_phi       : Two-weight Type III_1 (0.65, 0.65*phi).
      - broadband_iii1: Bounded dense Type III_1 sequence 0.45 + 1.50 * frac(sqrt(j+2)) in [0.45, 1.95].
      - unbounded_i_inf: Unbounded control 0.23 + 0.17*sqrt(j+1) + 0.05*sin(j+1) (Type I_inf by Araki-Woods).
    """
    if N == 0:
        return np.zeros(0, dtype=np.float64)
    idx = np.arange(N)
    phi_gr = 0.5 * (1.0 + math.sqrt(5.0))
    if kind == "irr_sqrt2":
        return np.where(idx % 2 == 0, 0.85, 0.85 * math.sqrt(2.0))
    if kind == "irr_phi":
        return np.where(idx % 2 == 0, 0.65, 0.65 * phi_gr)
    if kind == "rat_pi_over_3":
        return np.where(idx % 2 == 0, math.pi / 3.0, 2.0 * math.pi / 3.0)
    if kind == "broadband_iii1":
        return 0.45 + 1.50 * (np.sqrt(idx + 2.0) % 1.0)
    if kind == "unbounded_i_inf":
        return 0.23 + 0.17 * np.sqrt(idx + 1.0) + 0.05 * np.sin(idx + 1.0)
    raise ValueError(kind)


def build_clt_packet_qubits(
    N: int, Vw: float, nu_max: float = 12.0, w: float = 1.0
) -> Tuple[np.ndarray, np.ndarray, float]:
    """Constructive weak-coupling CLT discretization of Zhang-Liu's sine witness.
    Uses Gauss-Legendre nodes nu_j in (0, nu_max) with lambda_j = pi * nu_j and
      theta_j^2 = (nu_j * g_tilde(nu_j)^2 * dnu_j) / (V_w * tanh(pi * nu_j)),
    exploiting the exact identity sech(pi*nu)/tanh(pi*nu) = 1/sinh(pi*nu).
    Returns (lambdas, thetas, uv_tail_fraction) without artificial rescaling of C_sine.
    """
    nodes, weights = np.polynomial.legendre.leggauss(N)
    nus = 0.5 * nu_max * (nodes + 1.0)
    dnu = 0.5 * nu_max * weights
    lams = math.pi * nus
    gt2 = np.array([_g_tilde_packet(float(v), w) ** 2 for v in nus])
    th2_raw = (nus * gt2 / np.tanh(lams)) * dnu / Vw
    tail_frac = max(0.0, 1.0 - float(np.sum(th2_raw)))
    # Keep raw unrescaled quadrature weights so sum(th2) = 1 - tail_frac (no artificial rescaling)
    ths = np.sqrt(th2_raw)
    return lams, ths, tail_frac


def verify_section_2() -> Dict[str, object]:
    """Verify unified beta=2*pi boost flow, 112x112 matrix checks, apples-to-apples
    dressing signs, Araki-Woods classification, fixed-theta vs. CLT full-window L^inf/L^2
    errors, Bohr almost-periodicity, and Duhamel reconciliation."""
    T_bek = 2.0 * math.pi
    T_hod = 4.0 * math.pi * math.pi / math.log(3.0)
    wb = semiclassical_witness(T_bek, w=1.0)
    wh = semiclassical_witness(T_hod, w=1.0)

    check(abs(wb["G0"] - 0.23533976) < 1e-7, "ZL G_1(0)", f"{wb['G0']:.8f}")
    check(abs(wb["GT"] - 0.00211484) < 1e-7, "ZL G_1(2pi)", f"{wb['GT']:.8f}")
    check(abs(wb["Vw"] - 3.5287277) < 2e-6, "ZL V_1", f"{wb['Vw']:.7f}")
    check(abs(wb["Dw"] - 0.02433252) < 1e-7, "ZL D_1(2pi)", f"{wb['Dw']:.8f}")
    check(abs(wh["Dw"] - 0.02455300) < 1e-7, "Hod D_1(T_Hod)", f"{wh['Dw']:.8f}")

    # Verify Hod spacing (alpha_A = 4 ln 3 => delta = ln(3)/(2*pi)) exact 1:1 resonance with Type III_{1/3} (lambda = (1/2) ln 3)
    lam_hod_iii = 0.5 * math.log(3.0)
    Fs_hod_res, Fw_hod_res, _ = dressed_sine_closed_form(
        np.full(6, lam_hod_iii), np.ones(6), np.array([0.0, T_hod])
    )
    check(abs(float(Fw_hod_res[1]) - 1.0) < 1e-14, "Hod alpha_A=4 ln 3 resonates exactly with Type III_{1/3} at T_Hod")
    check(abs(float(Fs_hod_res[1]) - 1.0) < 1e-14, "Hod Type III_{1/3} sine exact recurrence at T_Hod")

    # Full 112x112 tensor-product matrix verification under unified H_B = (x_hat + K_N)/(2*pi)
    # Tested on BOTH Table 1 benchmark parameters (0.85, 0.85*sqrt(2), theta=1.0) AND general (0.65, 0.65*sqrt(2), theta=0.6)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
    I2 = np.eye(2, dtype=np.complex128)
    dim_q, M_area = 16, 7
    m_vals = np.arange(-3, 4, dtype=np.float64)
    # Bare area operator x_hat = A/4 has spacing 2*pi*delta = 2*pi (for delta = 1)
    x_hat = np.diag(2.0 * math.pi * m_vals).astype(np.complex128)
    O_area = (np.diag(np.ones(M_area - 1), 1) + np.diag(np.ones(M_area - 1), -1)).astype(np.complex128)
    p_area = np.exp(-0.25 * m_vals ** 2)
    p_area /= float(np.sum(p_area))
    rho_area = np.diag(p_area).astype(np.complex128)
    I_q, I_a = np.eye(dim_q, dtype=np.complex128), np.eye(M_area, dtype=np.complex128)

    bare_err = 0.0
    sine_err = 0.0
    coup_err = 0.0
    for tag4, lams4, ths4 in (
        ("table1_params", [0.85, 0.85 * math.sqrt(2.0), 0.85, 0.85 * math.sqrt(2.0)], [1.0] * 4),
        ("general_params", [0.65, 0.65 * math.sqrt(2.0), 0.65, 0.65 * math.sqrt(2.0)], [0.6] * 4),
    ):
        K_N = np.zeros((dim_q, dim_q), dtype=np.complex128)
        X_sum = np.zeros((dim_q, dim_q), dtype=np.complex128)
        rho_N = np.array([[1.0]], dtype=np.complex128)
        for j in range(4):
            ops_z, ops_x = [I2] * 4, [I2] * 4
            ops_z[j], ops_x[j] = sz, sx
            Zj, Xj = ops_z[0], ops_x[0]
            for k in range(1, 4):
                Zj = np.kron(Zj, ops_z[k])
                Xj = np.kron(Xj, ops_x[k])
            K_N += lams4[j] * Zj + math.log(2.0 * math.cosh(lams4[j])) * np.eye(dim_q)
            X_sum += ths4[j] * Xj
            p0 = math.exp(-lams4[j]) / (2.0 * math.cosh(lams4[j]))
            rho_N = np.kron(rho_N, np.diag([p0, 1.0 - p0]))
        W_N = expm(1j * X_sum)
        S_N = (W_N - W_N.conj().T) / 2.0j

        # Unified physical boost generator H_B = (x_hat + K_N) / (2*pi)
        H_B = (np.kron(I_q, x_hat) + np.kron(K_N, I_a)) / (2.0 * math.pi)
        rho_tot_half = np.diag(np.sqrt(np.diag(np.kron(rho_N, rho_area)).real)).astype(np.complex128)

        def mat_ret(B_op: np.ndarray, eta: float) -> complex:
            U = expm(1j * eta * H_B)
            Be = U @ B_op @ U.conj().T
            num = np.trace(rho_tot_half @ B_op.conj().T @ rho_tot_half @ Be)
            den = np.trace(rho_tot_half @ B_op.conj().T @ rho_tot_half @ B_op)
            return complex(num / den)

        b_err = abs(mat_ret(np.kron(I_q, O_area), T_bek) - 1.0)
        etas_t = np.array([0.0, 1.37, T_bek, 2.0 * T_bek])
        Fs_mat = np.array([mat_ret(np.kron(S_N, I_a), float(et)) for et in etas_t])
        Fc_mat = np.array([mat_ret(np.kron(W_N, O_area), float(et)) for et in etas_t])
        F_area = np.array([
            complex(
                np.trace(np.diag(np.sqrt(p_area)) @ O_area @ np.diag(np.sqrt(p_area))
                         @ expm(1j * et * (x_hat / (2.0 * math.pi))) @ O_area @ expm(-1j * et * (x_hat / (2.0 * math.pi))))
                / np.trace(np.diag(np.sqrt(p_area)) @ O_area @ np.diag(np.sqrt(p_area)) @ O_area)
            )
            for et in etas_t
        ])
        Fs_cf, Fw_cf, _ = dressed_sine_closed_form(np.array(lams4), np.array(ths4), etas_t)
        s_err = float(np.max(np.abs(Fs_mat - Fs_cf)))
        c_err = float(np.max(np.abs(Fc_mat - F_area * Fw_cf)))
        bare_err = max(bare_err, b_err)
        sine_err = max(sine_err, s_err)
        coup_err = max(coup_err, c_err)

        check(b_err < 1e-14, f"Bare-area exact recurrence 112x112 ({tag4})", f"{b_err:.2e}")
        check(s_err < 1e-14, f"Dressed sine closed form vs 112x112 ({tag4})", f"{s_err:.2e}")
        check(c_err < 1e-14, f"Area-coupled Weyl factorization vs 112x112 ({tag4})", f"{c_err:.2e}")

    # Verify KMS beta=2*pi analyticity of one-sided thermal correlator at eta = +i*pi and +2*pi*i
    lam_kms = 0.85
    p0_k = math.exp(-lam_kms) / (2.0 * math.cosh(lam_kms))
    p1_k = 1.0 - p0_k
    one_sided_ipi = p0_k * math.exp(lam_kms) + p1_k * math.exp(-lam_kms)
    one_sided_2pi = p0_k * math.exp(2.0 * lam_kms) + p1_k * math.exp(-2.0 * lam_kms)
    check(abs(one_sided_ipi - 1.0 / math.cosh(lam_kms)) < 1e-15, "Beta=2pi KMS analyticity at +i*pi equals sech(lam)")
    check(abs(one_sided_2pi - 1.0) < 1e-15, "Beta=2pi KMS periodicity at +2*pi*i equals 1")

    # Apples-to-apples +/- dressing sign table on continuous-area L^2(R)_x Fourier grid
    M_grid, L_box = 192, 28.0
    dx = L_box / M_grid
    x_g = np.arange(M_grid) * dx - 0.5 * L_box
    k_g = 2.0 * math.pi * np.fft.fftfreq(M_grid, d=dx)
    psi_x = np.exp(-0.5 * x_g ** 2).astype(np.complex128)
    psi_x /= np.linalg.norm(psi_x)
    lam1 = 0.7
    k0 = +lam1 + math.log(2.0 * math.cosh(lam1))
    k1 = -lam1 + math.log(2.0 * math.cosh(lam1))
    shift_fft = lambda v, c: np.fft.ifft(np.exp(1j * k_g * c) * np.fft.fft(v))

    # Action on |1> <- |0> ladder entry (k_diff = k1 - k0 = -2*lam1):
    # B_+ = U_+ a U_+^dag shifts x -> x + (k1 - k0); B_- = U_- a U_-^dag shifts x -> x + (k0 - k1)
    # 1) Against q_hat_1 = x + K_1:
    #    [q_hat_1, B_+] = 0
    #    [q_hat_1, a]   = (k1 - k0) a
    #    [q_hat_1, B_-] = 2 (k1 - k0) B_-
    c_q1_Bp = float(np.linalg.norm((x_g + k1) * shift_fft(psi_x, k1 - k0) - shift_fft((x_g + k0) * psi_x, k1 - k0)))
    c_q1_Bm = float(np.linalg.norm(
        (x_g + k1) * shift_fft(psi_x, k0 - k1) - shift_fft((x_g + k0) * psi_x, k0 - k1)
        - 2.0 * (k1 - k0) * shift_fft(psi_x, k0 - k1)
    ))
    # 2) Against q_hat = x (U_- q_hat_1 U_-^dag):
    #    [q_hat, B_+] = -(k1 - k0) B_+
    #    [q_hat, a]   = 0
    #    [q_hat, B_-] = +(k1 - k0) B_-
    c_q_Bp = float(np.linalg.norm(
        x_g * shift_fft(psi_x, k1 - k0) - shift_fft(x_g * psi_x, k1 - k0)
        + (k1 - k0) * shift_fft(psi_x, k1 - k0)
    ))
    q_Bm = x_g * shift_fft(psi_x, k0 - k1) - shift_fft(x_g * psi_x, k0 - k1)
    c_q_Bm = float(np.linalg.norm(q_Bm - (k1 - k0) * shift_fft(psi_x, k0 - k1)))
    check(c_q1_Bp < 1e-13, "Apples-to-apples [q_1, B_+] = 0", f"{c_q1_Bp:.2e}")
    check(c_q1_Bm < 1e-13, "Apples-to-apples [q_1, B_-] = 2(k1-k0) B_-", f"{c_q1_Bm:.2e}")
    check(c_q_Bp < 1e-13, "Apples-to-apples [q, B_+] = -(k1-k0) B_+", f"{c_q_Bp:.2e}")
    check(c_q_Bm < 1e-13, "Apples-to-apples [q, B_-] = +(k1-k0) B_-", f"{c_q_Bm:.2e}")
    check(abs(float(np.linalg.norm(q_Bm)) - 2.0 * lam1) < 1e-12, "||[q, B_-] psi|| = 2*lam1")

    # Araki-Woods ITPFI_2 classification test: sum_j min(p0, p1)
    j_large = np.arange(20000)
    lams_iii1_long = make_modular_weights("broadband_iii1", len(j_large))
    lams_iinf_long = make_modular_weights("unbounded_i_inf", len(j_large))
    p0_iii1 = 1.0 / (1.0 + np.exp(2.0 * lams_iii1_long))
    p0_iinf = 1.0 / (1.0 + np.exp(2.0 * lams_iinf_long))
    # Bounded Type III_1 tail diverges linearly (>= N / (1 + e^{3.9}))
    aw_lower_bound = len(j_large) / (1.0 + math.exp(3.9))
    check(float(np.sum(p0_iii1)) >= aw_lower_bound, "Bounded Type III_1 sum min(p0,p1) diverges linearly")
    # Unbounded sqrt(j) control converges (< 100 for all N -> inf, Type I_inf)
    tail_iinf_last = float(np.sum(p0_iinf[10000:]))
    check(tail_iinf_last < 1e-10, "Unbounded sqrt(j) Araki-Woods tail converges (Type I_inf)", f"{tail_iinf_last:.2e}")

    # Full-window reference curve O_sc(eta) on [0, T_bek]
    etas_win = np.linspace(0.0, T_bek, 401)
    O_sc_win = semiclassical_witness_curve(etas_win, wb["Vw"], w=1.0)
    check(abs(float(O_sc_win[0]) - wb["O0"]) < 1e-11, "O_sc(0) quadrature agreement")
    check(abs(float(O_sc_win[-1]) - wb["OT"]) < 1e-11, "O_sc(2pi) quadrature agreement")

    # Regime A: Fixed theta = 1.0 sweep (N = 2..12) with honest full-window L^inf and L^2 errors
    theta_mode = 1.0
    sweep = []
    for N in (2, 4, 6, 8, 10, 12):
        entry: Dict[str, object] = {"N": N}
        for kind in ("irr_sqrt2", "irr_phi", "rat_pi_over_3", "broadband_iii1"):
            lams = make_modular_weights(kind, N)
            ths = np.full(N, theta_mode, dtype=np.float64)
            Fs_w, Fw_w, Cs_w = dressed_sine_closed_form(lams, ths, etas_win)
            Fs_3T, Fw_3T, _ = dressed_sine_closed_form(lams, ths, np.array([3.0 * T_bek]))
            # Honest full-window errors (both rescaled to O_sc(0) AND raw unrescaled)
            diff_resc = wb["O0"] * Fs_w - O_sc_win
            linf_resc = float(np.max(np.abs(diff_resc)))
            l2_resc = float(np.sqrt(np.trapezoid(diff_resc ** 2, etas_win) / T_bek))
            diff_raw = Cs_w - O_sc_win
            linf_raw = float(np.max(np.abs(diff_raw)))
            entry[kind] = {
                "F_sine_T": float(Fs_w[-1]),
                "F_weyl_T": float(Fw_w[-1]),
                "F_weyl_3T": float(Fw_3T[0]),
                "F_sine_3T": float(Fs_3T[0]),
                "Linf_resc": linf_resc,
                "L2_resc": l2_resc,
                "Linf_raw": linf_raw,
                "H_B_norm": float(np.sum(np.abs(lams)) / (2.0 * math.pi)),
            }
        sweep.append(entry)

    # Exact r_+ and r_- branch rates for irr_sqrt2 (0.85, 0.85*sqrt(2)) at T = 2*pi
    l1, l2 = 0.85, 0.85 * math.sqrt(2.0)
    c2_t, s2_t = math.cos(theta_mode) ** 2, math.sin(theta_mode) ** 2
    r_plus = lambda lv: (c2_t + (s2_t / math.cosh(lv)) * math.cos(2.0 * lv)) / (c2_t + s2_t / math.cosh(lv))
    r_minus = lambda lv: (c2_t - (s2_t / math.cosh(lv)) * math.cos(2.0 * lv)) / (c2_t + s2_t / math.cosh(lv))
    c_weyl_sqrt2 = -0.5 * (math.log(abs(r_plus(l1))) + math.log(abs(r_plus(l2))))
    c_minus_sqrt2 = -0.5 * (math.log(abs(r_minus(l1))) + math.log(abs(r_minus(l2))))
    c_sin_sqrt2 = min(c_weyl_sqrt2, c_minus_sqrt2)
    check(c_minus_sqrt2 < c_weyl_sqrt2, "irr_sqrt2 (0.85) exercises slower r_- branch (cos(2*lam)<0)")
    # Verify exact exponential scaling of F_sine(T) matches c_sin_sqrt2 (NOT c_weyl_sqrt2)
    ratio_10_12 = abs(sweep[4]["irr_sqrt2"]["F_sine_T"] / sweep[5]["irr_sqrt2"]["F_sine_T"])
    emp_rate = 0.5 * math.log(ratio_10_12)
    check(abs(emp_rate - c_sin_sqrt2) < 1e-5, "Empirical F_sin decay rate matches r_- branch c_sin",
          f"{emp_rate:.6f} vs {c_sin_sqrt2:.6f}")

    # Rational Type III_{e^{-2pi/3}} exact 3T recurrence for ALL N (both Weyl and sine!)
    for row in sweep:
        check(abs(row["rat_pi_over_3"]["F_weyl_3T"] - 1.0) < 1e-13, f"Rational 3T Weyl recurrence N={row['N']}")
        check(abs(row["rat_pi_over_3"]["F_sine_3T"] - 1.0) < 1e-13, f"Rational 3T sine recurrence N={row['N']}")

    # Fixed-theta honest audit: full-window L^inf error stays O(0.1-0.3 D_1) even at N=12!
    check(sweep[5]["irr_sqrt2"]["Linf_resc"] > 0.1 * wb["Dw"], "Fixed-theta N=12 has honest O(1) intermediate-eta error")
    check(sweep[5]["broadband_iii1"]["Linf_resc"] > 0.1 * wb["Dw"], "Fixed-theta broadband N=12 has intermediate-eta error")

    # Hod period check at N=12
    hod_vals = {}
    for kind in ("irr_sqrt2", "irr_phi", "broadband_iii1"):
        Fs_h, _, _ = dressed_sine_closed_form(make_modular_weights(kind, 12), np.ones(12), np.array([0.0, T_hod]))
        hod_vals[kind] = abs(float(Fs_h[1]))
        check(hod_vals[kind] < 0.05, f"Hod T_Hod N=12 suppression ({kind})", f"{hod_vals[kind]:.3e}")

    # Regime B: Constructive weak-coupling CLT discretization (ZERO rescaling, full-window L^inf & L^2!)
    clt_rows = []
    for N_clt in (16, 32, 64, 128, 256):
        lams_c, ths_c, tail_f = build_clt_packet_qubits(N_clt, wb["Vw"], nu_max=12.0, w=1.0)
        _, _, Cs_c = dressed_sine_closed_form(lams_c, ths_c, etas_win)
        diff_c = Cs_c - O_sc_win
        linf_c = float(np.max(np.abs(diff_c)))
        l2_c = float(np.sqrt(np.trapezoid(diff_c ** 2, etas_win) / T_bek))
        eps0_c = abs(float(Cs_c[0] - wb["O0"]))
        epsT_c = abs(float(Cs_c[-1] - wb["OT"]))
        clt_rows.append({
            "N": N_clt,
            "tail_frac": tail_f,
            "eps0": eps0_c,
            "epsT": epsT_c,
            "Linf_abs": linf_c,
            "L2_abs": l2_c,
            "H_B_norm": float(np.sum(lams_c) / (2.0 * math.pi)),
            "ratio_below_D1": wb["Dw"] / linf_c,
        })
    # Verify monotonic O(1/N) decay of unrescaled full-window L^inf error well below D_1(2*pi)
    for i in range(len(clt_rows) - 1):
        check(clt_rows[i + 1]["Linf_abs"] < clt_rows[i]["Linf_abs"],
              f"CLT full-window L^inf decreases N={clt_rows[i]['N']}->{clt_rows[i+1]['N']}")
    check(clt_rows[-1]["Linf_abs"] < 1e-4, "CLT N=256 unrescaled L^inf < 1e-4", f"{clt_rows[-1]['Linf_abs']:.3e}")
    check(clt_rows[-1]["ratio_below_D1"] > 500.0, "CLT N=256 unrescaled L^inf >500x below D_1")

    # Extended-window Bohr almost-periodicity / Dirichlet test over eta in [4, 200] (and [4, 300])
    etas_ext = np.linspace(4.0, 300.0, 30000)
    w1_1b, w2_1b = 1.0 / math.cosh(l1), 1.0 / math.cosh(l2)
    F_1b = (w1_1b * np.cos(l1 * etas_ext / math.pi) + w2_1b * np.cos(l2 * etas_ext / math.pi)) / (w1_1b + w2_1b)
    _, Fw_2w, _ = dressed_sine_closed_form(make_modular_weights("irr_sqrt2", 12), np.ones(12), etas_ext)
    _, Fw_bb, _ = dressed_sine_closed_form(make_modular_weights("broadband_iii1", 12), np.ones(12), etas_ext)
    mask_200 = etas_ext <= 200.0
    max_1b = float(np.max(np.abs(F_1b[mask_200])))
    idx_2w_200 = int(np.argmax(np.abs(Fw_2w[mask_200])))
    max_2w_200, eta_2w_200 = float(abs(Fw_2w[idx_2w_200])), float(etas_ext[idx_2w_200])
    idx_2w_300 = int(np.argmax(np.abs(Fw_2w)))
    max_2w_300, eta_2w_300 = float(abs(Fw_2w[idx_2w_300])), float(etas_ext[idx_2w_300])
    max_bb_200 = float(np.max(np.abs(Fw_bb[mask_200])))
    max_bb_300 = float(np.max(np.abs(Fw_bb)))
    check(abs(max_1b - 0.9957325) < 1e-4, "1-body 2-weight fails to decay on [4,200]", f"{max_1b:.6f}")
    check(max_2w_200 > 0.85, "2-weight N=12 Dirichlet spike on [4,200]", f"{max_2w_200:.4f}@{eta_2w_200:.2f}")
    check(max_2w_300 > 0.95, "2-weight N=12 strong Dirichlet almost-recurrence on [4,300]", f"{max_2w_300:.4f}@{eta_2w_300:.2f}")
    check(max_bb_200 < 0.01, "Bounded Type III_1 broadband N=12 window suppression on [4,200]", f"{max_bb_200:.4f}")
    check(max_bb_300 < 0.02, "Bounded Type III_1 broadband N=12 window suppression on [4,300]", f"{max_bb_300:.4f}")

    # Duhamel Section 3.3 reconciliation under unified H_{B,matter} = K_N / (2*pi)
    for scale in (1e-4, 5e-4, 1e-3, 5e-3, 0.85):
        lams_d = np.array([scale, scale * math.sqrt(2.0)] * 4)
        E_norm = float(np.sum(lams_d) / (2.0 * math.pi))
        _, _, Cs_d = dressed_sine_closed_form(lams_d, np.ones(8), np.array([0.0, T_bek]))
        shift = abs(float(Cs_d[0] - Cs_d[1]))
        check(shift <= 2.0 * T_bek * E_norm + 1e-15, f"Duhamel inequality scale={scale}")
    check(sweep[5]["irr_sqrt2"]["H_B_norm"] / wb["E_crit"] > 1000.0,
          "Unified ||K_12/(2*pi) - cI|| > 1000 E_crit")

    return {
        "wb": wb, "wh": wh, "bare_err": bare_err, "sine_err": sine_err, "coup_err": coup_err,
        "c_q1_Bp": c_q1_Bp, "c_q1_Bm": c_q1_Bm, "c_q_Bp": c_q_Bp, "c_q_Bm": c_q_Bm,
        "c_weyl_sqrt2": c_weyl_sqrt2, "c_minus_sqrt2": c_minus_sqrt2, "c_sin_sqrt2": c_sin_sqrt2,
        "max_1b": max_1b, "max_2w_200": max_2w_200, "eta_2w_200": eta_2w_200,
        "max_2w_300": max_2w_300, "eta_2w_300": eta_2w_300,
        "max_bb_200": max_bb_200, "max_bb_300": max_bb_300,
        "sweep": sweep, "clt_rows": clt_rows, "hod_vals": hod_vals,
    }


# ==============================================================================
# SECTION III VERIFICATION — BANDWIDTH-MATCHED LANCZOS & KRYLOV MICROSCOPE
# ==============================================================================

def build_s2_dec_laplacian(pts: np.ndarray, tris: np.ndarray) -> np.ndarray:
    """star_0-symmetrized circumcentric DEC 0-form Hodge Laplacian:
    Delta_tilde_0 = star_0^{-1/2} d_0^T star_1 d_0 star_0^{-1/2}."""
    N = len(pts)
    edges = np.unique(np.vstack([tris[:, [0, 1]], tris[:, [1, 2]], tris[:, [0, 2]]]), axis=0)
    E = len(edges)
    ek = edges[:, 0].astype(np.int64) * N + edges[:, 1].astype(np.int64)
    d0 = sparse.csc_matrix(
        (np.tile([-1.0, 1.0], E), (np.repeat(np.arange(E), 2), edges.ravel())),
        shape=(E, N),
    )
    p0, p1, p2 = pts[tris[:, 0]], pts[tris[:, 1]], pts[tris[:, 2]]
    e01, e12, e20 = p1 - p0, p2 - p1, p0 - p2
    areas = 0.5 * np.linalg.norm(np.cross(e01, -e20), axis=1)
    cot0 = np.sum((p1 - p0) * (p2 - p0), axis=1) / (2.0 * areas)
    cot1 = np.sum((p0 - p1) * (p2 - p1), axis=1) / (2.0 * areas)
    cot2 = np.sum((p0 - p2) * (p1 - p2), axis=1) / (2.0 * areas)
    i01 = np.searchsorted(ek, tris[:, 0].astype(np.int64) * N + tris[:, 1].astype(np.int64))
    i12 = np.searchsorted(ek, tris[:, 1].astype(np.int64) * N + tris[:, 2].astype(np.int64))
    i02 = np.searchsorted(ek, tris[:, 0].astype(np.int64) * N + tris[:, 2].astype(np.int64))
    s1 = np.zeros(E, dtype=np.float64)
    np.add.at(s1, i01, 0.5 * cot2)
    np.add.at(s1, i12, 0.5 * cot0)
    np.add.at(s1, i02, 0.5 * cot1)
    s0 = np.zeros(N, dtype=np.float64)
    l01, l12, l20 = np.sum(e01 ** 2, axis=1), np.sum(e12 ** 2, axis=1), np.sum(e20 ** 2, axis=1)
    np.add.at(s0, tris[:, 0], 0.125 * (l01 * cot2 + l20 * cot1))
    np.add.at(s0, tris[:, 1], 0.125 * (l01 * cot2 + l12 * cot0))
    np.add.at(s0, tris[:, 2], 0.125 * (l12 * cot0 + l20 * cot1))
    check(bool(np.all(s0 > 0.0) and np.all(s1 > 0.0)), "Positive circumcentric Hodge stars")
    is0 = sparse.diags(1.0 / np.sqrt(s0))
    return (is0 @ d0.T @ sparse.diags(s1) @ d0 @ is0).toarray()


def build_akers_irr_spectrum(N_q: int, delta_bare: float = 1.0, Lam: float = 16.0) -> Tuple[np.ndarray, np.ndarray]:
    """Incommensurate dressed transition spectrum on [-Lam, Lam] built from
    bare spacing delta_bare and N_q irrational qubit boost shifts lambda_j / pi."""
    lams_q = np.array([
        (0.41 * math.pi) * math.sqrt(math.sqrt(2.0) - 1.0) / (1.0 + 0.55 * j)
        if j % 2 else (0.31 * math.pi) / (1.0 + 0.63 * j)
        for j in range(N_q)
    ])
    shifts = np.array([0.0], dtype=np.float64)
    for lj in lams_q:
        # Boost transition frequency per qubit is lambda_j / pi
        w_q = lj / math.pi
        shifts = np.concatenate([shifts - w_q, shifts, shifts + w_q])
    fracs = np.unique(np.round(np.unique(np.round(shifts, 12)) % delta_bare, 10))
    keep = [fracs[0]]
    for x in fracs[1:]:
        if x - keep[-1] > 0.04:
            keep.append(x)
    fracs = np.array(keep)
    m_max = int(math.ceil(Lam / delta_bare)) + 1
    bare_pts = np.arange(-m_max, m_max + 1, dtype=np.float64) * delta_bare
    all_f = (bare_pts[:, None] + fracs[None, :]).ravel()
    all_f = all_f[np.abs(all_f) <= Lam]
    all_f = np.unique(np.round(np.concatenate([-all_f, [0.0], all_f]), 10))
    dw = np.empty_like(all_f)
    dw[1:-1] = 0.5 * (all_f[2:] - all_f[:-2])
    dw[0] = 0.5 * (all_f[1] - all_f[0])
    dw[-1] = 0.5 * (all_f[-1] - all_f[-2])
    return all_f, continuum_p1(all_f) * dw


def build_delaunay_test_spectrum(Lam: float = 16.0, V: int = 60, seed: int = 702) -> Tuple[np.ndarray, np.ndarray]:
    """Phenomenological incommensurate test spectrum formed by rescaling pairwise
    differences sqrt(mu_i) - sqrt(mu_j) of a random Delaunay S^2 Hodge 0-Laplacian to [-Lam, Lam]."""
    rng = np.random.default_rng(seed)
    pts = rng.normal(size=(V, 3))
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    L0 = build_s2_dec_laplacian(pts, np.sort(ConvexHull(pts).simplices, axis=1))
    ev = np.sqrt(np.maximum(eigvalsh(L0), 0.0))
    diffs = np.sort((ev[:, None] - ev[None, :]).ravel())
    diffs = diffs * (Lam / float(np.max(np.abs(diffs))))
    keep = [diffs[0]]
    for x in diffs[1:]:
        if x - keep[-1] > 0.07:
            keep.append(x)
    f_del = np.unique(np.round(np.concatenate([-np.array(keep), [0.0], np.array(keep)]), 10))
    dw_d = np.empty_like(f_del)
    dw_d[1:-1] = 0.5 * (f_del[2:] - f_del[:-2])
    dw_d[0] = 0.5 * (f_del[1] - f_del[0])
    dw_d[-1] = 0.5 * (f_del[-1] - f_del[-2])
    return f_del, continuum_p1(f_del) * dw_d


def dmv_positivity_cutoff(theta: float) -> int:
    """Exact strict-positivity cutoff L(theta) = max{l >= 0 : 1 - theta^2 l(l+1) > 0},
    handling exact-equality boundary l(l+1) = 1/theta^2 cleanly."""
    root = 0.5 * (-1.0 + math.sqrt(1.0 + 4.0 / (theta * theta)))
    L_max = int(math.ceil(root)) - 1
    while 1.0 - (theta * theta) * (L_max + 1) * (L_max + 2) > 0.0:
        L_max += 1
    while L_max > 0 and 1.0 - (theta * theta) * L_max * (L_max + 1) <= 0.0:
        L_max -= 1
    return L_max


def verify_section_3() -> Dict[str, object]:
    """Verify exact su(1,1) continuum Lanczos prefactor, Poisson aliasing law,
    Akers dyadic 16*pi recurrence, bandwidth-matched comparison across 5 families,
    and bandwidth sweep Lambda in {8, 12, 16, 20, 24}."""
    etas = np.linspace(0.0, 2.0 * math.pi, 301)
    F1_cont = 1.0 / (np.cosh(0.5 * etas) ** 2)
    CK1_cont_2pi = math.cosh(2.0 * math.pi) - 1.0
    CK2_cont_2pi = 2.0 * CK1_cont_2pi
    b1_exact = 0.5 * math.sqrt(2.0)
    b5_exact = 0.5 * math.sqrt(30.0)

    check(abs(CK1_cont_2pi - 266.74676) < 1e-4, "Continuum C_K^(1)(2pi)")
    check(abs(CK2_cont_2pi - 533.49352) < 1e-4, "Continuum C_K^(2)(2pi)")
    check(abs(b1_exact - 0.70710678) < 1e-7, "Exact su(1,1) b_1 = 1/sqrt(2)")

    # Verify DMV exact-boundary edge case: theta = 1/sqrt(12) => l=3 gives P_3 = 0, so L = 2!
    check(dmv_positivity_cutoff(1.0 / math.sqrt(12.0)) == 2, "DMV exact boundary l(l+1)=1/theta^2 handled strictly")

    rows: Dict[str, Dict[str, float]] = {}

    etas_pi = np.array([0.0, math.pi])

    def eval_model(name: str, freqs: np.ndarray, weights: np.ndarray, cap: int = 260) -> Dict[str, float]:
        fc, wc = collapse_spectrum(freqs, weights)
        l1 = lanczos_from_spectrum(fc, wc, max_steps=min(len(fc), cap))
        F1, CK1, nerr1, tail1 = krylov_evolution(l1, etas)
        l2 = quadratic_focusing_lanczos(fc, wc, max_steps=160)
        F2_pi, CK2_pi, nerr2, tail2_pi = krylov_evolution(l2, etas_pi)
        check(l1["orth_err"] < 1e-13, f"Lanczos orth {name}", f"{l1['orth_err']:.2e}")
        check(l1["tridiag_err"] < 1e-12, f"Lanczos tridiag {name}", f"{l1['tridiag_err']:.2e}")
        check(nerr1 < 1e-13, f"Krylov prob norm {name}", f"{nerr1:.2e}")
        check(abs(complex(F2_pi[1]) - complex(F1[150]) ** 2) < 1e-12,
              f"Exact self-convolution F_2(pi) = F_1(pi)^2 ({name})")
        check(nerr2 < 1e-12, f"Quadratic Krylov norm {name}", f"{nerr2:.2e}")
        if int(l1["D_K"]) == cap:
            check(tail1 < 1e-30, f"Cap-limited D_K={cap} tail prob {name}", f"{tail1:.2e}")
        rec = {
            "D_K": int(l1["D_K"]),
            "max_err_F1": float(np.max(np.abs(F1.real - F1_cont))),
            "CK1_2pi": float(CK1[-1]),
            "b1": float(l1["b"][0]),
            "b5": float(l1["b"][4]),
            "b_tail": float(l1["b"][min(35, len(l1["b"]) - 1)]),
            "ratio_pi": float(CK2_pi[1] / max(CK1[150], 1e-12)),
            "tail_prob": tail1,
            "tail2_pi": tail2_pi,
        }
        rows[name] = rec
        return rec

    # (a) Bare lattices + Poisson aliasing verification + exact 2*pi/h recurrence check
    for delta, Lam in ((1.0, 16.0), (0.5, 16.0), (0.25, 8.0), (0.25, 12.0), (0.25, 16.0)):
        Nmax = int(round(Lam / delta))
        fl = np.arange(-Nmax, Nmax + 1, dtype=np.float64) * delta
        rec = eval_model(f"Bare(d={delta},L={Lam:.0f})", fl, continuum_p1(fl))
        if Lam == 16.0 and delta < 1.0:
            alias_pred = 1.0 / (math.cosh(0.5 * (2.0 * math.pi - 2.0 * math.pi / delta)) ** 2)
            check(abs(rec["max_err_F1"] - alias_pred) / alias_pred < 1e-2,
                  f"Poisson aliasing predicts bare d={delta}", f"{rec['max_err_F1']:.3e} vs {alias_pred:.3e}")

    # (b) Akers irrational (matched at Lam = 12, 16) & Sec. 4 dyadic h = 1/8 (Lam = 8, 12, 16, 20, 24)
    for N_q, Lam_a in ((3, 12.0), (6, 16.0)):
        fa, wa = build_akers_irr_spectrum(N_q, 1.0, Lam_a)
        eval_model(f"Akers_irr(N={N_q},L={Lam_a:.0f})", fa, wa)

    for Lam_d in (8.0, 12.0, 16.0, 20.0, 24.0):
        h_d = 0.125
        Nmax_d = int(round(Lam_d / h_d))
        fd = np.arange(-Nmax_d, Nmax_d + 1, dtype=np.float64) * h_d
        eval_model(f"Akers_dyad(h=1/8,L={Lam_d:.0f})", fd, continuum_p1(fd))

    # Explicitly verify exact 16*pi recurrence of the uniform h=1/8 dyadic lattice!
    fd16 = np.arange(-128, 129, dtype=np.float64) * 0.125
    l_dyad16 = lanczos_from_spectrum(*collapse_spectrum(fd16, continuum_p1(fd16)), max_steps=260)
    F_dyad_rec, CK_dyad_rec, _, _ = krylov_evolution(l_dyad16, np.array([0.0, 16.0 * math.pi]))
    check(abs(float(F_dyad_rec[1].real) - 1.0) < 1e-12, "Uniform h=1/8 dyadic grid recurs exactly at 16*pi")
    check(float(CK_dyad_rec[1]) < 1e-20, "Uniform h=1/8 dyadic C_K(16*pi) returns to 0")

    # (c) Unstructured random Delaunay S^2 test spectrum (matched at Lam = 12, 16)
    for Lam_del in (12.0, 16.0):
        f_del, w_del = build_delaunay_test_spectrum(Lam=Lam_del, V=60, seed=702)
        eval_model(f"Delaunay_S2(V=60,L={Lam_del:.0f})", f_del, w_del)

    # (d) Dorau-Much-Verch O(theta^2) fuzzy S^2_theta test spectrum (uncapped for L<40, plus Lam=16 capped at theta=0.005)
    dmv_ck = []
    for th in (0.10, 0.05, 0.025, 0.005):
        L_max = dmv_positivity_cutoff(th)
        ells = np.arange(2, L_max + 1, dtype=np.float64)
        check(bool(np.all(1.0 - th * th * ells * (ells + 1.0) > 0.0)), f"DMV strict positivity L={L_max}")
        check(1.0 - th * th * (L_max + 1) * (L_max + 2) <= 0.0, f"DMV sharp cutoff L={L_max}")
        Lam_nc = min(0.4 * L_max, 16.0)
        d_nc = 0.25 if th > 0.01 else 0.125
        N_nc = int(round(Lam_nc / d_nc))
        f_nc = np.arange(-N_nc, N_nc + 1, dtype=np.float64) * d_nc
        w_nc = continuum_p1(f_nc) * np.maximum(1.0 - (th * f_nc / 0.4) ** 2, 1e-12)
        rec = eval_model(f"DMV(th={th},L={L_max})", f_nc, w_nc)
        dmv_ck.append(rec["CK1_2pi"])

    # Bandwidth-matched invariance check at Lam = 16 across all 5 non-recurring families!
    matched_16 = [
        rows["Bare(d=0.25,L=16)"]["CK1_2pi"],
        rows["Akers_irr(N=6,L=16)"]["CK1_2pi"],
        rows["Akers_dyad(h=1/8,L=16)"]["CK1_2pi"],
        rows["Delaunay_S2(V=60,L=16)"]["CK1_2pi"],
        rows["DMV(th=0.005,L=199)"]["CK1_2pi"],
    ]
    spread_16 = (max(matched_16) - min(matched_16)) / float(np.mean(matched_16))
    check(spread_16 < 0.06, "Bandwidth-matched Lam=16 C_K(2pi) clusters within 6% across all 5 families",
          f"spread={spread_16:.4f}")

    # Monotonicity in bandwidth Lambda
    bw_cks = [rows[f"Akers_dyad(h=1/8,L={L:.0f})"]["CK1_2pi"] for L in (8.0, 12.0, 16.0, 20.0, 24.0)]
    check(all(bw_cks[i] < bw_cks[i + 1] for i in range(len(bw_cks) - 1)), "C_K(2pi) increases monotonically with Lambda")
    check(rows["Bare(d=1.0,L=16)"]["CK1_2pi"] < 1e-12, "Bare d=1 recurs so C_K(2pi)=0")
    check(rows["Akers_dyad(h=1/8,L=16)"]["max_err_F1"] < 1e-14, "Akers dyadic matches F_1 to double precision")
    check(abs(rows["Akers_dyad(h=1/8,L=16)"]["b1"] - b1_exact) < 1e-5, "Dyadic b_1 matches 1/sqrt(2)")
    check(abs(rows["Akers_dyad(h=1/8,L=16)"]["b5"] - b5_exact) < 1e-4, "Dyadic b_5 matches 0.5*sqrt(30)")
    check(dmv_ck[0] < dmv_ck[1] < dmv_ck[2] < dmv_ck[3], "DMV C_K increases monotonically as theta->0")
    return {"rows": rows, "CK1_cont_2pi": CK1_cont_2pi, "spread_16": spread_16}


# ==============================================================================
# SECTION IV VERIFICATION — CHIRALITY BLINDNESS, RANK-2 ESCAPE & KRYLOV-DYSON
# ==============================================================================

def build_kerr_H(phi: float, M: int = 6, delta: float = 1.0, J: float = 0.45) -> np.ndarray:
    H = np.zeros((M, M), dtype=np.complex128)
    for i in range(M):
        H[i, i] = delta * (i - 0.5 * (M - 1)) * 0.5
        j, k = (i + 1) % M, (i + 2) % M
        H[i, j] += J * np.exp(1j * phi)
        H[j, i] += J * np.exp(-1j * phi)
        H[i, k] += 0.25 * J
        H[k, i] += 0.25 * J
    return H


def operator_krylov_gibbs(H: np.ndarray, B: np.ndarray, beta: float, etas: np.ndarray) -> Dict[str, object]:
    """Symmetric KMS operator Lanczos & Krylov evolution under (A|B)_rho = Tr(rho^{1/2} A^dag rho^{1/2} B)."""
    ev, U = eigh(H)
    p = np.exp(-beta * (ev - ev.min()))
    p /= float(np.sum(p))
    Be = U.conj().T @ B @ U
    norm_B = float(np.sum(np.sqrt(np.outer(p, p)) * (np.abs(Be) ** 2)))
    w = (np.sqrt(np.outer(p, p)) * (np.abs(Be) ** 2)).ravel() / norm_B
    f = (ev[:, None] - ev[None, :]).ravel()
    fc, wc = collapse_spectrum(f, w, tol=1e-12)
    lanc = lanczos_from_spectrum(fc, wc)
    F, CK, _, _ = krylov_evolution(lanc, etas)
    return {"a0": float(lanc["a"][0]), "b": lanc["b"], "F": F, "CK": CK, "norm_B": norm_B}


def operator_cross_corr(H: np.ndarray, X: np.ndarray, Y: np.ndarray, beta: float, etas: np.ndarray) -> np.ndarray:
    """Symmetric KMS cross-correlator G_{XY}(eta) = (X | e^{i eta H} Y e^{-i eta H})_rho."""
    ev, U = eigh(H)
    p = np.exp(-beta * (ev - ev.min()))
    p /= float(np.sum(p))
    Xe, Ye = U.conj().T @ X @ U, U.conj().T @ Y @ U
    W = (np.sqrt(np.outer(p, p)) * (Xe.conj() * Ye)).ravel()
    f = (ev[:, None] - ev[None, :]).ravel()
    return np.sum(W[:, None] * np.exp(1j * f[:, None] * etas[None, :]), axis=0)


def verify_section_4() -> Dict[str, object]:
    """Verify real-port & single-shear blindness, complex-port counterexample,
    symmetric KMS rank-2 escape (with exact a_0 normalization and G_{+x}(-phi)=G_{x+}(+phi)),
    toy helicity-odd potential split, and Krylov-Dyson bound."""
    M, phi0, beta = 6, 0.70, 0.8
    etas = np.linspace(0.0, 6.0, 121)
    P0 = np.zeros((M, M), dtype=np.complex128); P0[0, 0] = 1.0
    hp = np.zeros((M, M), dtype=np.complex128); hp[0, 1] = hp[1, 0] = 1.0 / math.sqrt(2.0)
    hx = np.zeros((M, M), dtype=np.complex128); hx[1, 2] = hx[2, 1] = 1.0 / math.sqrt(2.0)
    Bp = (hp + 1j * hx) / math.sqrt(2.0)
    Bm = (hp - 1j * hx) / math.sqrt(2.0)

    # Verify necessity of real-|0> hypothesis via 2x2 sigma_y counterexample
    sy = np.array([[0.0, -1j], [1j, 0.0]], dtype=np.complex128)
    v_cplx = np.array([1.0, 1j], dtype=np.complex128) / math.sqrt(2.0)
    check(abs((v_cplx.conj() @ sy @ v_cplx) - 1.0) < 1e-15 and abs((v_cplx.conj() @ sy.T @ v_cplx) + 1.0) < 1e-15,
          "Complex |0> counterexample confirms necessity of real P_0 in Thm 2(1)")

    Hp, Hm = build_kerr_H(+phi0, M), build_kerr_H(-phi0, M)
    check(bool(np.allclose(Hm, Hp.T, atol=1e-15)), "Exact transposition symmetry H(-phi)=H(phi)^T")

    for name, op in (("P0", P0), ("h_+", hp), ("h_x", hx)):
        rp, rm = operator_krylov_gibbs(Hp, op, beta, etas), operator_krylov_gibbs(Hm, op, beta, etas)
        check(float(np.max(np.abs(rp["F"] - rm["F"]))) < 1e-14, f"Chirality blindness F ({name})")
        check(float(np.max(np.abs(rp["CK"] - rm["CK"]))) < 1e-14, f"Chirality blindness C_K ({name})")
        check(abs(rp["a0"]) < 1e-14, f"Zero Lanczos drift ({name})")

    rp_B, rm_B = operator_krylov_gibbs(Hp, Bp, beta, etas), operator_krylov_gibbs(Hm, Bp, beta, etas)
    rp_Bm = operator_krylov_gibbs(Hp, Bm, beta, etas)

    # Verify exact identity a_0 = -Im(h_+ | [H, h_x])_rho / (B_+ | B_+)_rho
    ev_p, U_p = eigh(Hp)
    p_p = np.exp(-beta * (ev_p - ev_p.min())); p_p /= float(np.sum(p_p))
    rho_half = U_p @ np.diag(np.sqrt(p_p)) @ U_p.conj().T
    a0_formula = -float(np.trace(rho_half @ hp @ rho_half @ (Hp @ hx - hx @ Hp)).imag) / rp_B["norm_B"]
    check(abs(rp_B["a0"] - a0_formula) < 1e-14, "Exact a_0 = -Im(h_+|[H,h_x])_rho / (B_+|B_+)_rho")

    max_F_diff = float(np.max(np.abs(rp_B["F"] - rm_B["F"])))
    max_Im_F = float(np.max(np.abs(rp_B["F"].imag)))
    nb = min(len(rp_B["b"]), len(rm_B["b"]))
    b_even_err = float(np.max(np.abs(rp_B["b"][:nb] - rm_B["b"][:nb])))
    ck_even_err = float(np.max(np.abs(rp_B["CK"] - rm_B["CK"])))
    check(abs(max_F_diff - 2.0 * max_Im_F) < 1e-14, "Exact |F(+phi)-F(-phi)| = 2|Im F(+phi)|")
    check(abs(rp_B["a0"] + rm_B["a0"]) < 1e-14, "Exact antisymmetry a_0(-phi)=-a_0(+phi)")
    check(abs(rp_B["a0"] + rp_Bm["a0"]) < 1e-14, "Exact helicity flip a_0(B_-)=-a_0(B_+)")
    check(b_even_err < 1e-13 and ck_even_err < 1e-13, "Pure H^T leaves b_n(B_+) and C_K(B_+) invariant")

    # Verify exact G_{+x}(-phi) = G_{x+}(+phi) and odd cross-correlator antisymmetry
    g_px_p = operator_cross_corr(Hp, hp, hx, beta, etas)
    g_xp_p = operator_cross_corr(Hp, hx, hp, beta, etas)
    g_px_m = operator_cross_corr(Hm, hp, hx, beta, etas)
    g_xp_m = operator_cross_corr(Hm, hx, hp, beta, etas)
    check(float(np.max(np.abs(g_px_m - g_xp_p))) < 1e-14, "Exact KMS transposition G_{+x}(-phi) = G_{x+}(+phi)")
    odd_p = 0.5 * (g_px_p - g_xp_p)
    odd_m = 0.5 * (g_px_m - g_xp_m)
    check(float(np.max(np.abs(odd_p + odd_m))) < 1e-14, "Exact odd cross-correlator antisymmetry")

    phis = np.linspace(-math.pi + 0.15, math.pi - 0.15, 25)
    a0s = np.array([operator_krylov_gibbs(build_kerr_H(float(p), M), Bp, beta, np.array([0.0]))["a0"] for p in phis])
    check(float(np.max(np.abs(a0s + a0s[::-1]))) < 1e-14, "25-point odd parity of a_0(B_+; phi)")

    # Toy helicity-odd potential H_pm = H(+-phi) +- kappa * V_diag (inequivalent to transposition)
    # Tested on BOTH real shear probe h_+ (benchmark in Table 3 / Fig. 2b) AND complex helicity seed B_+
    kappa_odd = 0.35
    V_diag = np.diag(np.linspace(-1.0, 1.0, M) ** 2).astype(np.complex128)
    r_odd_p = operator_krylov_gibbs(Hp + kappa_odd * V_diag, hp, beta, etas)
    r_odd_m = operator_krylov_gibbs(Hm - kappa_odd * V_diag, hp, beta, etas)
    nb_odd = min(len(r_odd_p["b"]), len(r_odd_m["b"]))
    b_odd_split = float(np.max(np.abs(r_odd_p["b"][:nb_odd] - r_odd_m["b"][:nb_odd])))
    ck_odd_split = float(np.max(np.abs(r_odd_p["CK"] - r_odd_m["CK"])))
    check(b_odd_split > 1.0 and ck_odd_split > 5.0, "Toy helicity-odd potential splits b_n and C_K (probe h_+)")

    r_odd_Bp_p = operator_krylov_gibbs(Hp + kappa_odd * V_diag, Bp, beta, etas)
    r_odd_Bp_m = operator_krylov_gibbs(Hm - kappa_odd * V_diag, Bp, beta, etas)
    nb_odd_B = min(len(r_odd_Bp_p["b"]), len(r_odd_Bp_m["b"]))
    b_odd_split_Bp = float(np.max(np.abs(r_odd_Bp_p["b"][:nb_odd_B] - r_odd_Bp_m["b"][:nb_odd_B])))
    ck_odd_split_Bp = float(np.max(np.abs(r_odd_Bp_p["CK"] - r_odd_Bp_m["CK"])))
    check(b_odd_split_Bp > 1.0 and ck_odd_split_Bp > 2.0, "Toy helicity-odd potential splits b_n and C_K (probe B_+)")

    # Quadratic Krylov-Dyson bound vs Gronwall (D=40 -> 12D rank-2 block-Krylov port)
    D_bulk, r_port, m_blocks = 40, 2, 6
    H_bulk = np.diag(np.arange(-20, 20, dtype=np.float64) * 0.25).astype(np.complex128)
    for i in range(D_bulk - 1):
        H_bulk[i, i + 1] = H_bulk[i + 1, i] = 0.35
    for i in range(D_bulk - 2):
        H_bulk[i, i + 2] = 0.08 * np.exp(0.3j)
        H_bulk[i + 2, i] = 0.08 * np.exp(-0.3j)
    B_port = np.zeros((D_bulk, r_port), dtype=np.complex128)
    B_port[0, 0] = B_port[1, 1] = 1.0

    Q_blk = np.zeros((D_bulk, m_blocks * r_port), dtype=np.complex128)
    Q_blk[:, :r_port] = B_port
    for blk in range(1, m_blocks):
        W_blk = H_bulk @ Q_blk[:, (blk - 1) * r_port : blk * r_port]
        for _ in range(2):
            W_blk -= Q_blk[:, : blk * r_port] @ (Q_blk[:, : blk * r_port].conj().T @ W_blk)
        Qb, _ = np.linalg.qr(W_blk)
        Q_blk[:, blk * r_port : (blk + 1) * r_port] = Qb
    H_red = 0.5 * (Q_blk.conj().T @ H_bulk @ Q_blk + (Q_blk.conj().T @ H_bulk @ Q_blk).conj().T)
    B_red = Q_blk.conj().T @ B_port
    check(float(np.linalg.norm(B_port.conj().T @ B_port - np.eye(r_port), ord=2)) < 1e-15, "B_port isometry")
    check(float(np.linalg.norm(B_red.conj().T @ B_red - np.eye(r_port), ord=2)) < 1e-14, "B_red isometry")

    T_kd, n_steps = 4.0, 160
    dt = T_kd / n_steps
    ev_b, U_b = eigh(H_bulk)
    ev_r, U_r = eigh(H_red)
    Bb, Br = U_b.conj().T @ B_port, U_r.conj().T @ B_red
    eps_free = max(
        float(np.linalg.norm(
            Bb.conj().T @ (np.exp(-1j * t * ev_b)[:, None] * Bb)
            - Br.conj().T @ (np.exp(-1j * t * ev_r)[:, None] * Br),
            ord=2,
        ))
        for t in np.linspace(0.0, T_kd, n_steps + 1)
    )
    V0 = np.array([[0.6, 0.5 - 0.3j], [0.5 + 0.3j, -0.4]], dtype=np.complex128)
    V1 = np.array([[-0.3, 0.4 + 0.6j], [0.4 - 0.6j, 0.5]], dtype=np.complex128)
    V_mids = [math.cos(1.3 * tm) * V0 + math.sin(2.1 * tm) * V1 for tm in (np.arange(n_steps) + 0.5) * dt]
    L_base = float(sum(np.linalg.norm(Vm, ord=2) * dt for Vm in V_mids))

    kd_ratios = {}
    for L_t in (0.5, 2.0, 6.0, 10.0):
        sc = L_t / L_base
        Uf, Uc = np.eye(D_bulk, dtype=np.complex128), np.eye(H_red.shape[0], dtype=np.complex128)
        max_e = 0.0
        for Vm in V_mids:
            Vs = sc * Vm
            Uf = expm(-1j * dt * (H_bulk + B_port @ Vs @ B_port.conj().T)) @ Uf
            Uc = expm(-1j * dt * (H_red + B_red @ Vs @ B_red.conj().T)) @ Uc
            max_e = max(max_e, float(np.linalg.norm(B_port.conj().T @ Uf @ B_port - B_red.conj().T @ Uc @ B_red, ord=2)))
        kd_b = eps_free * (1.0 + 2.0 * L_t + 0.5 * L_t * L_t)
        gr_b = eps_free * math.exp(L_t)
        check(max_e <= kd_b + 1e-14, f"Krylov-Dyson bound L={L_t}", f"{max_e:.3e} vs {kd_b:.3e}")
        kd_ratios[L_t] = (max_e, kd_b, gr_b, gr_b / kd_b, kd_b / max(max_e, 1e-300))
    return {
        "eps_free": eps_free, "kd_ratios": kd_ratios,
        "b_odd_split": b_odd_split, "ck_odd_split": ck_odd_split,
        "ck_odd_p6": float(r_odd_p["CK"][-1]), "ck_odd_m6": float(r_odd_m["CK"][-1]),
        "b_odd_split_Bp": b_odd_split_Bp, "ck_odd_split_Bp": ck_odd_split_Bp,
        "ck_odd_Bp_p6": float(r_odd_Bp_p["CK"][-1]), "ck_odd_Bp_m6": float(r_odd_Bp_m["CK"][-1]),
        "max_F_diff": max_F_diff, "max_Im_F": max_Im_F, "a0_p": rp_B["a0"],
        "max_odd_cross": float(np.max(np.abs(odd_p))),
    }


# ==============================================================================
# SECTION V VERIFICATION — NON-CIRCULAR HODGE-FED CROSSED-PRODUCT PROXY
# ==============================================================================

def gaussian_ee(K: np.ndarray, reg_idx: np.ndarray) -> Tuple[float, np.ndarray]:
    """Exact Gaussian ground-state symplectic entanglement entropy of scalar 0-form."""
    ev, U = np.linalg.eigh(K)
    sq = np.sqrt(np.maximum(ev, 1e-12))
    UA = U[reg_idx, :]
    XA = 0.5 * (UA * (1.0 / sq)[None, :]) @ UA.T
    PA = 0.5 * (UA * sq[None, :]) @ UA.T
    Lx = np.linalg.cholesky(XA + 1e-15 * np.eye(len(reg_idx)))
    nu = np.sqrt(np.maximum(eigvalsh(Lx.T @ PA @ Lx), 0.25))
    vp, vm = nu + 0.5, np.maximum(nu - 0.5, 1e-300)
    S = float(np.sum(vp * np.log(vp) - np.where(nu > 0.5 + 1e-14, vm * np.log(vm), 0.0)))
    return S, np.sort(nu)[::-1]


def qubit_lambda_for_entropy(S_target: float) -> float:
    def h2(lam: float) -> float:
        p0 = math.exp(-lam) / (2.0 * math.cosh(lam))
        p1 = 1.0 - p0
        return -(p0 * math.log(p0) + p1 * math.log(p1)) - S_target
    return float(optimize.brentq(h2, 1e-9, 40.0, xtol=1e-15, rtol=1e-15))


def subdivide_s2(pts: np.ndarray, tris: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    vlist = list(pts)
    cache: Dict[Tuple[int, int], int] = {}

    def mid(i: int, j: int) -> int:
        key = (i, j) if i < j else (j, i)
        if key not in cache:
            m = pts[i] + pts[j]
            m /= np.linalg.norm(m)
            cache[key] = len(vlist)
            vlist.append(m)
        return cache[key]

    nt = []
    for a, b, c in tris:
        ab, bc, ca = mid(int(a), int(b)), mid(int(b), int(c)), mid(int(c), int(a))
        nt.extend([[a, ab, ca], [b, bc, ab], [c, ca, bc], [ab, bc, ca]])
    return np.array(vlist, dtype=np.float64), np.sort(np.array(nt, dtype=np.int64), axis=1)


def verify_dyadic_grid_trace_noncircular(
    r: int, new_lams: Sequence[float], P_obs: np.ndarray
) -> Tuple[float, float]:
    """Non-circular test of Akers-Moosa-Reinking Sec. 4 dyadic-grid trace compatibility:
    Builds actual coarse grid G_r (spacing h_r = 2^{-r}) and fine grid G_{r+1} (h_{r+1} = h_r/2),
    quantizes each modular weight onto positive dyadic multiples h_{r+1} * Z_{>0},
    places an interior-supported piecewise-constant matrix observable A_r(x) = f(x) P_obs,
    and directly compares full-grid sums tau_hat_{r+1}(gamma_r(A_r)) vs tau_hat_r(A_r).
    Returns (trace_residual, max_weight_quantization_shift).
    """
    h_r = 0.5 ** r
    h_next = 0.5 ** (r + 1)
    # Quantize strictly positively onto h_{r+1} * Z_{>0} (never flooring to 0)
    int_lams = [max(1, int(round(lj / h_next))) for lj in new_lams]
    lams_q = [m * h_next for m in int_lams]
    max_q_shift = max(abs(lq - lj) for lq, lj in zip(lams_q, new_lams))

    # Build branch shifts eps_b in integer units of h_{r+1}
    eps_int = np.array([0], dtype=np.int64)
    for m in int_lams:
        eps_int = np.concatenate([eps_int + m, eps_int - m])
    Z_new = float(np.prod([2.0 * math.cosh(lq) for lq in lams_q]))

    # Grid half-extent large enough that shifted support stays strictly inside G_{r+1}
    max_shift_val = float(np.max(np.abs(eps_int))) * h_next
    half_extent = max(12.0, 4.0 + max_shift_val + 2.0)
    M_coarse = int(math.ceil(half_extent / h_r))
    k_coarse = np.arange(-M_coarse, M_coarse + 1, dtype=np.int64)
    x_coarse = k_coarse * h_r
    # Interior-supported envelope strictly vanishing for |x| >= 3.0 (well inside [-half_extent, half_extent])
    env_coarse = np.where(np.abs(x_coarse) < 3.0, np.cos(math.pi * x_coarse / 6.0) ** 2 * np.exp(-x_coarse), 0.0)
    tr_P = float(np.trace(P_obs).real)
    tau_coarse = (math.exp(h_r) - 1.0) * float(np.sum(np.exp(x_coarse) * env_coarse)) * tr_P

    # Build fine grid G_{r+1} with 2 fine points per coarse cell: k_fine = 2*k_coarse and 2*k_coarse + 1
    M_fine_min = 2 * (-M_coarse)
    M_fine_max = 2 * M_coarse + 1
    n_fine = M_fine_max - M_fine_min + 1
    k_fine = np.arange(M_fine_min, M_fine_max + 1, dtype=np.int64)
    y_fine = k_fine * h_next
    # Piecewise-constant lift of A_r onto fine grid: A_r(2k * h_{r+1}) = A_r((2k+1) * h_{r+1}) = A_r(k * h_r)
    env_fine = np.repeat(env_coarse, 2)
    check(len(env_fine) == n_fine, "Fine grid cell alignment")

    # Directly evaluate gamma_r(A_r)(y) = direct_sum_b A_r(y + eps_b) on G_{r+1}
    sum_fine = 0.0
    exp_y = np.exp(y_fine)
    for sh in eps_int:
        src_idx = (k_fine + sh) - M_fine_min
        valid = (src_idx >= 0) & (src_idx < n_fine)
        # Verify zero boundary leakage (support of A_r never hits boundary under shift)
        shifted_env = np.zeros(n_fine, dtype=np.float64)
        shifted_env[valid] = env_fine[src_idx[valid]]
        # Confirm boundary points were strictly zero
        check(float(np.max(np.abs(env_fine[~valid]))) == 0.0 if np.any(~valid) else True,
              f"Dyadic grid interior support (no boundary leakage, r={r})")
        sum_fine += float(np.sum(exp_y * shifted_env)) * tr_P

    tau_fine = ((math.exp(h_next) - 1.0) / Z_new) * sum_fine
    return abs(tau_fine - tau_coarse), max_q_shift


def verify_akers_chain(
    tag: str, new_lams_seq: Sequence[Sequence[float]], q0_mean: float, sigma_g: float, t_center: float = 1.3
) -> Dict[str, object]:
    M_x, x_min, x_max = 512, -28.0, 28.0
    dx = (x_max - x_min) / M_x
    xs = x_min + np.arange(M_x, dtype=np.float64) * dx
    exp_x = np.exp(xs)
    # Wavefunction g(q) = (pi * sigma_g^2)^{-1/4} exp(-(q - q0)^2 / (2 * sigma_g^2))
    g_sq = lambda q: (1.0 / (math.sqrt(math.pi) * sigma_g)) * np.exp(-((q - q0_mean) ** 2) / (sigma_g ** 2))
    H_g = 0.5 * (1.0 + math.log(math.pi * sigma_g * sigma_g))
    S_gen_exact = q0_mean + H_g

    def kappas_probs(lams: Sequence[float]) -> Tuple[np.ndarray, np.ndarray]:
        k, p = np.array([0.0]), np.array([1.0])
        for lam in lams:
            k0, k1 = +lam + math.log(2.0 * math.cosh(lam)), -lam + math.log(2.0 * math.cosh(lam))
            k = np.concatenate([k + k0, k + k1])
            p = np.concatenate([p * math.exp(-k0), p * math.exp(-k1)])
        return k, p

    rng = np.random.default_rng(7023)
    dim0 = 1 << len(new_lams_seq[0])
    A0 = rng.normal(size=(dim0, dim0)) + 1j * rng.normal(size=(dim0, dim0))
    M0 = A0 @ A0.conj().T; M0 /= float(np.trace(M0).real)
    B0 = rng.normal(size=(dim0, dim0)) + 1j * rng.normal(size=(dim0, dim0))
    P0 = B0 @ B0.conj().T; P0 /= float(np.trace(P0).real)
    ev_M0 = np.maximum(eigvalsh(M0), 1e-300)
    S_M0 = float(-np.sum(ev_M0 * np.log(ev_M0)))

    env_obs = lambda x: np.exp(-0.5 * ((x - 0.5) / 1.4) ** 2 - x)
    env_exc = lambda x: (1.0 / (math.sqrt(math.pi) * 1.2)) * np.exp(-((x - 2.0) ** 2) / (1.2 ** 2))

    cum_lams: List[float] = []
    tail_lams: List[float] = []
    tau_prev, sgen_exc_prev = None, None
    max_tr = max_rho_r = max_rho_e = max_sg_r = max_sg_e = max_s4 = max_offdiag = 0.0
    stages = []

    for r, new_lams in enumerate(new_lams_seq):
        cum_lams.extend(new_lams)
        if r > 0:
            tail_lams.extend(new_lams)
        ka, pa = kappas_probs(cum_lams)
        kt, pt = kappas_probs(tail_lams)

        tau_r = float(dx * np.sum(exp_x[:, None] * env_obs(xs[:, None] + kt[None, :])) * float(np.trace(P0).real))
        if tau_prev is not None:
            max_tr = max(max_tr, abs(tau_r - tau_prev))
        tau_prev = tau_r

        sig_r = pa[None, :] * g_sq(xs[:, None] + ka[None, :])
        vr_r = np.exp(-xs)[:, None] * sig_r
        w_sig_e = pt[None, :] * env_exc(xs[:, None] + kt[None, :])
        w_vr_e = np.exp(-xs)[:, None] * w_sig_e
        if r > 0:
            kp, pp = kappas_probs(cum_lams[: len(cum_lams) - len(new_lams)])
            kn, pn = kappas_probs(new_lams)
            x_sh = xs[:, None, None] + kn[None, :, None]
            vr_push = (np.exp(-x_sh) * pp[None, None, :] * g_sq(x_sh + kp[None, None, :])).reshape(M_x, -1)
            max_rho_r = max(max_rho_r, float(np.max(np.abs(vr_r - vr_push))))

            ktp, ptp = kappas_probs(tail_lams[: len(tail_lams) - len(new_lams)])
            w_push = (np.exp(-x_sh) * ptp[None, None, :] * env_exc(x_sh + ktp[None, None, :])).reshape(M_x, -1)
            max_rho_e = max(max_rho_e, float(np.max(np.abs(w_vr_e - w_push)) * float(ev_M0.max())))

            # Non-circular test of density-matrix compatibility on FULL A_{r+1} including
            # off-diagonal new-qubit observables via explicit purified GNS vector |Omega_new>
            # in H_L (x) H_R and full dense matrix trace Tr(Rho_push @ B_new) (zero np.diag(B_new)!)
            dim_new = len(kn)
            dim_old = len(kp)
            C_new = rng.normal(size=(dim_new, dim_new)) + 1j * rng.normal(size=(dim_new, dim_new))
            B_new_mat = 0.5 * (C_new + C_new.conj().T)  # dense Hermitian with non-zero off-diagonals
            B_off_only = B_new_mat - np.diag(np.diag(B_new_mat))
            check(float(np.linalg.norm(B_off_only, ord="fro")) > 0.1,
                  f"{tag} B_new_mat has nontrivial off-diagonal norm (r={r})")

            # Build explicit purified GNS state |Psi_{r+1}> on H_{new,L} (x) H_{new,R} (dim = dim_new^2)
            # and full Kronecker operator B_new (x) I_R (dim_new <= 8 so dim_new^2 <= 64)
            B_kron = np.kron(B_new_mat, np.eye(dim_new, dtype=np.complex128))
            B_off_kron = np.kron(B_off_only, np.eye(dim_new, dtype=np.complex128))
            env_w = env_obs(xs)
            # Amplitudes psi_amp[x, b, a] = sqrt(p_a * p_b * g^2(x + k_a + k_b))
            psi_amp = np.sqrt(np.maximum(sig_r.reshape(M_x, dim_new, dim_old), 0.0))
            vr_3d = vr_push.reshape(M_x, dim_new, dim_old)
            exp_direct = 0.0
            exp_trace = 0.0
            off_direct = 0.0
            off_trace = 0.0
            for ia in range(dim_old):
                # Purified vectors for all x at old branch ia: shape (M_x, dim_new^2)
                # entry (x, b * dim_new + b) = psi_amp[x, b, ia]
                psi_mat = np.zeros((M_x, dim_new * dim_new), dtype=np.complex128)
                diag_idx = np.arange(dim_new) * (dim_new + 1)
                psi_mat[:, diag_idx] = psi_amp[:, :, ia]
                # Full GNS expectation <Psi | (B_new (x) I_R) | Psi> via matrix-vector product
                exp_x_dir = np.sum(psi_mat.conj() * (psi_mat @ B_kron.T), axis=1).real
                exp_direct += float(dx * np.sum(env_w * exp_x_dir))
                off_x_dir = np.sum(psi_mat.conj() * (psi_mat @ B_off_kron.T), axis=1).real
                off_direct += float(dx * np.sum(env_w * off_x_dir))

                # Full canonical trace Tr(Rho_push(x, ia) @ B_new_mat) via dense matrix product
                # Rho_push_sum_ia = sum_x dx * exp(x) * env_w(x) * diag(vr_3d[x, :, ia])
                rho_eff_diag = dx * np.sum((exp_x * env_w)[:, None] * vr_3d[:, :, ia], axis=0)
                rho_eff_mat = np.diag(rho_eff_diag).astype(np.complex128)
                exp_trace += float(np.trace(rho_eff_mat @ B_new_mat).real)
                off_trace += float(np.trace(rho_eff_mat @ B_off_only).real)

            max_offdiag = max(max_offdiag, abs(exp_direct - exp_trace), abs(off_direct), abs(off_trace))

            # Non-circular Sec. 4 dyadic-grid trace compatibility on actual multi-point grid
            s4_res, _ = verify_dyadic_grid_trace_noncircular(r, new_lams, P0)
            max_s4 = max(max_s4, s4_res)

        x_exp = float(dx * np.sum(xs[:, None] * sig_r))
        pos_s = sig_r > 1e-300
        S_cq = float(-dx * np.sum(np.where(pos_s, sig_r * np.log(np.where(pos_s, sig_r, 1.0)), 0.0)))
        S_mat = S_cq - H_g
        pos_r = vr_r > 1e-300
        S_gen = float(-dx * np.sum(exp_x[:, None] * np.where(pos_r, vr_r * np.log(np.where(pos_r, vr_r, 1.0)), 0.0)))
        max_sg_r = max(max_sg_r, abs(S_gen - S_gen_exact), abs((x_exp + S_cq) - S_gen_exact))

        x_e = float(dx * np.sum(xs[:, None] * w_sig_e))
        pos_e = w_sig_e > 1e-300
        S_gen_e = x_e + float(-dx * np.sum(np.where(pos_e, w_sig_e * np.log(np.where(pos_e, w_sig_e, 1.0)), 0.0)) + S_M0)
        if sgen_exc_prev is not None:
            max_sg_e = max(max_sg_e, abs(S_gen_e - sgen_exc_prev))
        sgen_exc_prev = S_gen_e

        if r == 0:
            comm_norm = 0.0
            comm_norm_per_qubit = 0.0
            n_tail = 0
        else:
            n_tail = len(tail_lams)
            dim_t = 1 << n_tail
            U_d = np.exp(1j * t_center * kt)
            cmat = np.zeros((dim_t, dim_t), dtype=np.complex128)
            idx_all = np.arange(dim_t)
            for j in range(n_tail):
                fl = idx_all ^ (1 << j)
                cmat[idx_all, fl] += U_d[idx_all] - U_d[fl]
            comm_norm = float(np.linalg.svd(cmat, compute_uv=False)[0])
            comm_analytic = float(2.0 * sum(abs(math.sin(t_center * lj)) for lj in tail_lams))
            check(abs(comm_norm - comm_analytic) < 1e-12,
                  f"{tag} SVD commutator matches exact 2*sum|sin(t*lam)| r={r}")
            # ||O_r||_op = ||sum_{j=1}^{n_tail} X_j||_op = n_tail
            comm_norm_per_qubit = comm_norm / float(n_tail)

        stages.append({
            "x_exp": x_exp, "S_mat": S_mat, "S_gen": S_gen,
            "comm_norm": comm_norm, "comm_norm_normed": comm_norm_per_qubit,
            "n_tail": n_tail, "n_new": len(new_lams),
        })

    # Verify discrete resonance caveat in Thm 4(4): at t = pi / lam_m, single-qubit commutator vanishes
    lam_res = tail_lams[0]
    t_res = math.pi / lam_res
    u0_res = complex(math.cos(t_res * lam_res), math.sin(t_res * lam_res))
    u1_res = complex(math.cos(-t_res * lam_res), math.sin(-t_res * lam_res))
    check(abs(u0_res - u1_res) < 1e-14, f"{tag} discrete resonance t=pi/lam gives u0=u1")

    check(max_tr < 1e-13, f"{tag} Ref.[AMR] Sec.3 continuous trace compat", f"{max_tr:.2e}")
    check(max_s4 < 1e-13, f"{tag} Ref.[AMR] Sec.4 non-circular dyadic grid trace compat", f"{max_s4:.2e}")
    check(max_rho_r < 1e-13, f"{tag} ref density compat", f"{max_rho_r:.2e}")
    check(max_rho_e < 1e-13, f"{tag} exc density compat", f"{max_rho_e:.2e}")
    check(max_offdiag < 1e-13, f"{tag} off-diagonal A_{{r+1}} density compat", f"{max_offdiag:.2e}")
    check(max_sg_r < 1e-13, f"{tag} ref S_gen invariance", f"{max_sg_r:.2e}")
    check(max_sg_e < 1e-13, f"{tag} exc S_gen invariance", f"{max_sg_e:.2e}")
    norms = [s["comm_norm"] for s in stages]
    check(norms[0] == 0.0 and all(norms[i + 1] > norms[i] for i in range(len(norms) - 1)),
          f"{tag} raw center commutator increases with tail qubits")
    check(all(s["comm_norm_normed"] > 1.5 for s in stages[1:]),
          f"{tag} normalized center commutator stays O(1) per qubit")
    return {
        "stages": stages, "max_tr": max_tr, "max_s4": max_s4, "max_offdiag": max_offdiag,
        "max_rho_r": max_rho_r, "max_rho_e": max_rho_e, "max_sg_r": max_sg_r, "max_sg_e": max_sg_e,
    }


def verify_section_5() -> Dict[str, object]:
    """Verify refining 1D ring and 2D geodesic S^2 scalar Hodge entropy-matched proxy chains."""
    # 1D periodic ring N = 8 -> 64
    S1d = []
    for N in (8, 16, 32, 64):
        a = 1.0 / N
        k = np.arange(N, dtype=np.float64)
        wk = np.sqrt((2.0 / (a * a)) * (1.0 - np.cos(2.0 * math.pi * k / N)) + 1.0)
        xr, pr = np.fft.ifft(0.5 / wk).real, np.fft.ifft(0.5 * wk).real
        nA = N // 2
        idx = np.abs(np.arange(nA)[:, None] - np.arange(nA)[None, :])
        Lx = np.linalg.cholesky(xr[idx])
        nu = np.sqrt(np.maximum(eigvalsh(Lx.T @ pr[idx] @ Lx), 0.25))
        vp, vm = nu + 0.5, np.maximum(nu - 0.5, 1e-300)
        S1d.append(float(np.sum(vp * np.log(vp) - np.where(nu > 0.5 + 1e-14, vm * np.log(vm), 0.0))))
    lams_1d = [
        [qubit_lambda_for_entropy(0.55 * S1d[0]), qubit_lambda_for_entropy(0.45 * S1d[0])],
        [qubit_lambda_for_entropy(S1d[1] - S1d[0])],
        [qubit_lambda_for_entropy(S1d[2] - S1d[1])],
        [qubit_lambda_for_entropy(S1d[3] - S1d[2])],
    ]
    r1d = verify_akers_chain("1D_ring", lams_1d, q0_mean=4.0, sigma_g=1.1)

    # 2D geodesic S^2(1) V = 12 -> 42 -> 162 -> 642
    phi = 0.5 * (1.0 + math.sqrt(5.0))
    verts = np.array([
        [-1, phi, 0], [1, phi, 0], [-1, -phi, 0], [1, -phi, 0],
        [0, -1, phi], [0, 1, phi], [0, -1, -phi], [0, 1, -phi],
        [phi, 0, -1], [phi, 0, 1], [-phi, 0, -1], [-phi, 0, 1],
    ], dtype=np.float64)
    verts /= np.linalg.norm(verts, axis=1, keepdims=True)
    th = 0.12345
    R = np.array([[1.0, 0.0, 0.0], [0.0, math.cos(th), -math.sin(th)], [0.0, math.sin(th), math.cos(th)]])
    pts = verts @ R.T
    tris = np.sort(ConvexHull(pts).simplices, axis=1)

    S2d, modes_lvl, ncut_list = [], [], []
    for lvl in range(4):
        V = len(pts)
        edges = np.unique(np.vstack([tris[:, [0, 1]], tris[:, [1, 2]], tris[:, [0, 2]]]), axis=0)
        check(V - len(edges) + len(tris) == 2, f"S^2 Euler chi=2 lvl={lvl}")
        L0 = build_s2_dec_laplacian(pts, tris)
        in_A = pts[:, 2] >= 0.0
        ncut_list.append(int(np.sum(in_A[edges[:, 0]] != in_A[edges[:, 1]])))
        S_ee, nus = gaussian_ee(L0 + np.eye(V), np.where(in_A)[0])
        vp, vm = nus + 0.5, np.maximum(nus - 0.5, 1e-300)
        modes_lvl.append(vp * np.log(vp) - np.where(nus > 0.5 + 1e-14, vm * np.log(vm), 0.0))
        S2d.append(S_ee)
        if lvl < 3:
            pts, tris = subdivide_s2(pts, tris)

    lams_2d: List[List[float]] = []
    for lvl in range(4):
        if lvl == 0:
            lams_2d.append([qubit_lambda_for_entropy(S2d[0])])
        else:
            dS = S2d[lvl] - S2d[lvl - 1]
            m_new = max(1, int(math.ceil(dS / (0.85 * math.log(2.0)))))
            sm_c, sm_p = modes_lvl[lvl], modes_lvl[lvl - 1]
            sm_pp = np.zeros_like(sm_c); sm_pp[: len(sm_p)] = sm_p
            ds_m = np.maximum(sm_c - sm_pp, 0.0)
            top_w = np.sort(ds_m)[::-1][:m_new]
            shares = dS * (top_w / float(np.sum(top_w)))
            while np.any(shares >= 0.96 * math.log(2.0)):
                m_new += 1
                top_w = np.sort(ds_m)[::-1][:m_new]
                shares = dS * (top_w / float(np.sum(top_w)))
            lams_2d.append([qubit_lambda_for_entropy(float(sh)) for sh in shares])

    r2d = verify_akers_chain("2D_S2", lams_2d, q0_mean=6.0, sigma_g=1.2)
    check(ncut_list == [10, 22, 46, 94], "S^2 equatorial cut-edge counts", str(ncut_list))
    return {"S1d": S1d, "S2d": S2d, "ncut": ncut_list, "r1d": r1d, "r2d": r2d,
            "lams_1d": lams_1d, "lams_2d": lams_2d}


def main() -> None:
    t0 = time.perf_counter()
    s2 = verify_section_2()
    s3 = verify_section_3()
    s4 = verify_section_4()
    s5 = verify_section_5()
    dt = time.perf_counter() - t0

    print(f"ALL {CHECK_COUNT} VERIFICATION CHECKS PASSED IN {dt:.2f} s (0 warnings)")
    print(f"  Sec. II  : D_1(2pi)={s2['wb']['Dw']:.8f}, E_crit={s2['wb']['E_crit']:.8f}, "
          f"D_1(T_Hod)={s2['wh']['Dw']:.8f}")
    print(f"             112x112 bare_err={s2['bare_err']:.2e}, sine_err={s2['sine_err']:.2e}, "
          f"coup_err={s2['coup_err']:.2e}, sign_err={max(s2['c_q1_Bp'], s2['c_q1_Bm'], s2['c_q_Bp'], s2['c_q_Bm']):.2e}")
    print(f"             sqrt2(0.85) rates: c_Weyl={s2['c_weyl_sqrt2']:.4f}, c_-={s2['c_minus_sqrt2']:.4f} (governs F_sin)")
    print(f"             Fixed-theta N=12: sqrt2 |F_sin(T)|={abs(s2['sweep'][5]['irr_sqrt2']['F_sine_T']):.3e}, "
          f"Linf_resc={s2['sweep'][5]['irr_sqrt2']['Linf_resc']:.4f}, H_B_norm={s2['sweep'][5]['irr_sqrt2']['H_B_norm']:.3f}")
    print(f"             Broadband III_1 N=12: |F_sin(T)|={abs(s2['sweep'][5]['broadband_iii1']['F_sine_T']):.3e}, "
          f"max|Fw|_[4,200]={s2['max_bb_200']:.4f}, max|Fw|_[4,300]={s2['max_bb_300']:.4f}")
    print(f"             Dirichlet 2-wt N=12: 1-body_[4,200]={s2['max_1b']:.4f}, "
          f"W_12 max_[4,200]={s2['max_2w_200']:.4f}@{s2['eta_2w_200']:.2f}, "
          f"max_[4,300]={s2['max_2w_300']:.4f}@{s2['eta_2w_300']:.2f}")
    for r in s2["clt_rows"]:
        print(f"             CLT N={r['N']:3d}: eps0={r['eps0']:.2e}, epsT={r['epsT']:.2e}, "
              f"Linf_abs={r['Linf_abs']:.3e} ({r['ratio_below_D1']:.1f}x < D1), L2_abs={r['L2_abs']:.3e}, H_B={r['H_B_norm']:.1f}")
    print(f"  Sec. III : Lam=16 spread across 5 families={100*s3['spread_16']:.2f}%; "
          f"dyad(1/8,16) err={s3['rows']['Akers_dyad(h=1/8,L=16)']['max_err_F1']:.2e}, "
          f"CK={s3['rows']['Akers_dyad(h=1/8,L=16)']['CK1_2pi']:.3f} vs cont {s3['CK1_cont_2pi']:.3f}")
    print(f"  Sec. IV  : a0(+phi)={s4['a0_p']:.5f}, max|Im F|={s4['max_Im_F']:.4f}, odd_cross={s4['max_odd_cross']:.5f}; "
          f"toy odd split h_+ (db={s4['b_odd_split']:.4f}, dCK={s4['ck_odd_split']:.4f}), "
          f"B_+ (db={s4['b_odd_split_Bp']:.4f}, dCK={s4['ck_odd_split_Bp']:.4f}); "
          f"KD L=10 actual={s4['kd_ratios'][10.0][0]:.2e}, bound={s4['kd_ratios'][10.0][1]:.2e} "
          f"(slack={s4['kd_ratios'][10.0][4]:.1f}x, Gronwall/KD={s4['kd_ratios'][10.0][3]:.1f}x)")
    print(f"  Sec. V   : 1D tr={s5['r1d']['max_tr']:.2e}, s4={s5['r1d']['max_s4']:.2e}, sg={s5['r1d']['max_sg_r']:.2e}, "
          f"comm={s5['r1d']['stages'][-1]['comm_norm']:.4f} (normed={s5['r1d']['stages'][-1]['comm_norm_normed']:.4f})")
    print(f"             2D tr={s5['r2d']['max_tr']:.2e}, s4={s5['r2d']['max_s4']:.2e}, sg={s5['r2d']['max_sg_r']:.2e}, "
          f"comm={s5['r2d']['stages'][-1]['comm_norm']:.4f} (normed={s5['r2d']['stages'][-1]['comm_norm_normed']:.4f})")


if __name__ == "__main__":
    main()
