#!/usr/bin/env python3
"""Generate the three publication-grade vector PDF figures for the preprint:
  'Modular Crossed-Product Dressing, Horizon Shear Recurrence,
   and Polarized Krylov Probes of Discrete Black-Hole Horizons'

Every plotted curve is computed directly from exact matrix/spectral formulas
via the sibling standalone verifier ``verify_paper.py`` under the unified
beta = 2*pi boost convention H_B^(N) = (x_hat + K_N) / (2*pi).

Figures written into ``papers/crossed_product_krylov_horizons/``:
  1. fig1_modular_dephasing_recurrence.pdf
  2. fig2_krylov_microscope_and_chirality.pdf
  3. fig3_hodge_s2_crossed_product_refinement.pdf
"""

from __future__ import annotations

import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
import numpy as np
from scipy.linalg import eigh, expm

OUT_DIR = Path(__file__).resolve().parent
if str(OUT_DIR) not in sys.path:
    sys.path.insert(0, str(OUT_DIR))

import verify_paper as vp  # noqa: E402


PALETTE = {
    "navy": "#1B3A5C",
    "teal": "#0E7C7B",
    "crimson": "#C0392B",
    "amber": "#D4820A",
    "purple": "#6B4C9A",
    "slate": "#4A5568",
    "light_gray": "#CBD5E0",
    "sky": "#DBEAFE",
}


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Times New Roman"],
        "mathtext.fontset": "cm",
        "font.size": 8.0,
        "axes.labelsize": 7.8,
        "axes.titlesize": 8.1,
        "legend.fontsize": 5.5,
        "xtick.labelsize": 7.0,
        "ytick.labelsize": 7.0,
        "axes.linewidth": 0.75,
        "grid.linewidth": 0.45,
        "grid.alpha": 0.35,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.04,
        "pdf.fonttype": 42,
    })


def make_fig1() -> None:
    """Figure 1 (3 panels):
      (a) Full-window L^inf / L^2 error vs. N (fixed-theta stall vs. unrescaled CLT O(1/N) decay);
      (b) Waveforms on [0, 2*pi]: O_sc(eta) vs. fixed-theta N=12 over-damping vs. unrescaled CLT N=64;
      (c) Extended rapidity trace [0, 300] (N=12): exact 3T recurrence vs. Dirichlet spikes vs. bounded III_1.
    """
    fig = plt.figure(figsize=(7.68, 2.68))
    gs = GridSpec(1, 3, width_ratios=[1.04, 0.96, 1.14], wspace=0.33)

    T_bek = 2.0 * math.pi
    wb = vp.semiclassical_witness(T_bek, w=1.0)
    etas_win = np.linspace(0.0, T_bek, 401)
    O_sc_win = vp.semiclassical_witness_curve(etas_win, wb["Vw"], w=1.0)

    # Panel (a): Fixed-theta N=2..12 vs. Unrescaled CLT N=16..256 on log-log axes
    ax1 = fig.add_subplot(gs[0, 0])
    Ns_fix = np.array([2, 4, 6, 8, 10, 12])
    linf_fix_s2, fsin_fix_s2, linf_fix_bb = [], [], []
    for N in Ns_fix:
        ths = np.ones(int(N))
        Fs_s2, _, _ = vp.dressed_sine_closed_form(vp.make_modular_weights("irr_sqrt2", int(N)), ths, etas_win)
        Fs_bb, _, _ = vp.dressed_sine_closed_form(vp.make_modular_weights("broadband_iii1", int(N)), ths, etas_win)
        linf_fix_s2.append(float(np.max(np.abs(wb["O0"] * Fs_s2 - O_sc_win))))
        fsin_fix_s2.append(abs(float(Fs_s2[-1])))
        linf_fix_bb.append(float(np.max(np.abs(wb["O0"] * Fs_bb - O_sc_win))))

    Ns_clt = np.array([16, 32, 64, 128, 256])
    linf_clt, l2_clt = [], []
    for N_c in Ns_clt:
        lc, tc, _ = vp.build_clt_packet_qubits(int(N_c), wb["Vw"], nu_max=12.0, w=1.0)
        _, _, Cs_c = vp.dressed_sine_closed_form(lc, tc, etas_win)
        diff = Cs_c - O_sc_win
        linf_clt.append(float(np.max(np.abs(diff))))
        l2_clt.append(float(np.sqrt(np.trapezoid(diff ** 2, etas_win) / T_bek)))

    ax1.axhline(wb["Dw"], color=PALETTE["slate"], lw=1.05, ls=":", label=r"Bare $D_1(2\pi){=}0.0243$")
    ax1.loglog(Ns_fix, fsin_fix_s2, color=PALETTE["purple"], lw=1.1, ls="-.", marker="^", ms=2.8,
               label=r"Fixed $\theta{=}1$: $|F_{\sin}(T)|_{\sqrt{2}}$")
    ax1.loglog(Ns_fix, linf_fix_s2, color=PALETTE["crimson"], lw=1.35, ls="--", marker="o", ms=3.0,
               label=r"Fixed $\theta{=}1$: $\mathcal{E}_\infty^{\mathrm{resc}}$ ($\sqrt{2}$)")
    ax1.loglog(Ns_clt, linf_clt, color=PALETTE["navy"], lw=1.5, marker="s", ms=3.2,
               label=r"CLT (unrescaled) $\mathcal{E}_\infty$")
    ax1.loglog(Ns_clt, l2_clt, color=PALETTE["teal"], lw=1.3, marker="D", ms=2.8,
               label=r"CLT (unrescaled) $\mathcal{E}_2$")

    ax1.annotate(
        r"Over-damping stall",
        xy=(12.0, linf_fix_s2[-1]), xytext=(26.0, 9.2e-3),
        fontsize=5.0, color=PALETTE["crimson"], ha="left",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.88),
        arrowprops=dict(arrowstyle="->", color=PALETTE["crimson"], lw=0.7),
    )
    ax1.annotate(
        r"$O(1/N)$" + "\n" + r"($838\times{<}D_1$)",
        xy=(190.0, 4.1e-5), xytext=(110.0, 1.1e-3),
        fontsize=5.0, color=PALETTE["navy"], ha="center",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.90),
        arrowprops=dict(arrowstyle="->", color=PALETTE["navy"], lw=0.7),
    )

    ax1.set_xlim(1.7, 330.0)
    ax1.set_ylim(1.2e-5, 0.75)
    ax1.set_xlabel(r"Resolved modular qubits $N$")
    ax1.set_ylabel(r"Window error $\mathcal{E}_\infty,\mathcal{E}_2$ / $|F_{\sin}(T)|$")
    ax1.set_title(r"(a) Fixed-$\theta$ stall vs. CLT $O(1/N)$", pad=4)
    ax1.grid(True, which="major")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95, edgecolor=PALETTE["light_gray"],
               fontsize=4.65, handlelength=1.2, labelspacing=0.14)

    # Panel (b): Waveforms on [0, 2*pi] showing intermediate-eta collapse vs exact CLT match
    ax2 = fig.add_subplot(gs[0, 1])
    Fs_fix12, _, _ = vp.dressed_sine_closed_form(vp.make_modular_weights("irr_sqrt2", 12), np.ones(12), etas_win)
    lc64, tc64, _ = vp.build_clt_packet_qubits(64, wb["Vw"], nu_max=12.0, w=1.0)
    _, _, Cs_clt64 = vp.dressed_sine_closed_form(lc64, tc64, etas_win)

    ax2.plot(etas_win, 1e3 * O_sc_win, color="black", lw=1.6, label=r"Semiclassical $O_{\mathrm{sc}}(\eta)$")
    ax2.plot(etas_win, 1e3 * Cs_clt64, color=PALETTE["teal"], lw=1.35, ls="--",
             label=r"CLT $N{=}64$ (unrescaled)")
    ax2.plot(etas_win, 1e3 * (wb["O0"] * Fs_fix12), color=PALETTE["crimson"], lw=1.25, ls=":",
             label=r"Fixed $\theta{=}1$ ($N{=}12$, resc.)")

    idx_gap = int(np.argmax(np.abs(wb["O0"] * Fs_fix12 - O_sc_win)))
    eta_gap = float(etas_win[idx_gap])
    ax2.annotate(
        "", xy=(eta_gap, 1e3 * wb["O0"] * float(Fs_fix12[idx_gap])),
        xytext=(eta_gap, 1e3 * float(O_sc_win[idx_gap])),
        arrowprops=dict(arrowstyle="<->", color=PALETTE["crimson"], lw=0.85),
    )
    ax2.text(
        eta_gap + 1.55, 1e3 * 0.5 * (float(O_sc_win[idx_gap]) + wb["O0"] * float(Fs_fix12[idx_gap])) + 1.8,
        r"$\mathcal{E}_\infty{=}0.27 D_1$",
        fontsize=5.1, color=PALETTE["crimson"], ha="center",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.86),
    )

    ax2.set_xlim(0.0, T_bek)
    ax2.set_ylim(-0.8, 27.5)
    ax2.set_xticks([0.0, 0.5 * math.pi, math.pi, 1.5 * math.pi, 2.0 * math.pi])
    ax2.set_xticklabels([r"$0$", r"$\pi/2$", r"$\pi$", r"$3\pi/2$", r"$2\pi$"])
    ax2.set_xlabel(r"Boost rapidity $\eta$")
    ax2.set_ylabel(r"Witness correlation ($\times 10^{-3}$)")
    ax2.set_title(r"(b) Full-window profile on $[0, 2\pi]$", pad=4)
    ax2.grid(True)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor=PALETTE["light_gray"],
               fontsize=4.75, handlelength=1.25, labelspacing=0.15)

    # Panel (c): Extended rapidity trace eta in [0, 300] at N = 12
    ax3 = fig.add_subplot(gs[0, 2])
    etas_long = np.linspace(0.0, 300.0, 4500)
    etas_long = np.sort(np.unique(np.concatenate([
        etas_long,
        np.arange(1, 16) * (3.0 * T_bek),
        np.array([115.37, 278.98]),
    ])))
    ths12 = np.ones(12)
    _, Fw_rat, _ = vp.dressed_sine_closed_form(vp.make_modular_weights("rat_pi_over_3", 12), ths12, etas_long)
    _, Fw_2w, _ = vp.dressed_sine_closed_form(vp.make_modular_weights("irr_sqrt2", 12), ths12, etas_long)
    _, Fw_bb, _ = vp.dressed_sine_closed_form(vp.make_modular_weights("broadband_iii1", 12), ths12, etas_long)

    ax3.plot(etas_long, np.abs(Fw_rat), color=PALETTE["amber"], lw=0.68, alpha=0.80,
             label=r"$\mathrm{III}_{e^{-2\pi/3}}$ ($\frac{\pi}{3},\frac{2\pi}{3}$)")
    ax3.plot(etas_long, np.abs(Fw_2w), color=PALETTE["crimson"], lw=0.95, alpha=0.92,
             label=r"2-wt $\mathrm{III}_1$ ($\sqrt{2}$)")
    ax3.plot(etas_long, np.abs(Fw_bb), color=PALETTE["teal"], lw=1.35,
             label=r"Bounded $\mathrm{III}_1$")

    ax3.annotate(
        r"$3T{=}6\pi$",
        xy=(3.0 * T_bek, 1.00), xytext=(55.0, 0.85),
        fontsize=5.0, color=PALETTE["amber"], ha="center",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor=PALETTE["light_gray"], alpha=0.92),
        arrowprops=dict(arrowstyle="->", color=PALETTE["amber"], lw=0.7),
    )
    ax3.annotate(
        "Dirichlet\n" + r"$0.979$ ($\eta{\approx}279$)",
        xy=(278.98, 0.979), xytext=(212.0, 0.78),
        fontsize=5.0, color=PALETTE["crimson"], ha="center",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor=PALETTE["light_gray"], alpha=0.92),
        arrowprops=dict(arrowstyle="->", color=PALETTE["crimson"], lw=0.7),
    )
    ax3.text(
        155.0, 0.13,
        r"Bounded $\mathrm{III}_1$: $\max{=}0.0022$ on $[4,300]$",
        fontsize=4.9, color=PALETTE["teal"], ha="center",
        bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor=PALETTE["light_gray"], alpha=0.95),
    )

    ax3.set_xlim(0.0, 300.0)
    ax3.set_ylim(-0.04, 1.32)
    ax3.set_yticks([0.0, 0.25, 0.5, 0.75, 1.0])
    ax3.set_xlabel(r"Boost rapidity $\eta$")
    ax3.set_ylabel(r"Weyl amplitude $|F_{\mathrm{Weyl}}(\eta)|$")
    ax3.set_title(r"(c) Rapidity trace ($N{=}12$, $[0,300]$)", pad=4)
    ax3.grid(True)
    ax3.legend(loc="upper center", ncol=3, frameon=True, framealpha=0.96,
               edgecolor=PALETTE["light_gray"], fontsize=4.65, handlelength=1.0,
               columnspacing=0.55, handletextpad=0.35)

    out = OUT_DIR / "fig1_modular_dephasing_recurrence.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out.name}")


def make_fig2() -> None:
    """Figure 2: 3-panel bandwidth-matched Krylov detector, chirality & toy odd potential,
    and Krylov-Dyson quadratic bound."""
    fig = plt.figure(figsize=(7.68, 3.40))
    outer = GridSpec(1, 3, width_ratios=[1.05, 1.04, 1.0], wspace=0.46)

    # Column 0 — Panel (a): Lanczos b_n & bandwidth-controlled C_K(eta)
    gs_a = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0], height_ratios=[0.95, 1.15], hspace=0.45)
    ax_a1 = fig.add_subplot(gs_a[0])
    ax_a2 = fig.add_subplot(gs_a[1])

    etas_a = np.linspace(0.0, 2.0 * math.pi, 301)
    CK_cont = np.cosh(etas_a) - 1.0
    n_bn = np.arange(1, 21, dtype=np.float64)
    bn_cont = 0.5 * np.sqrt(n_bn * (n_bn + 1.0))

    def dyad_lanc(Lam: float):
        Nmax = int(round(Lam / 0.125))
        fd = np.arange(-Nmax, Nmax + 1, dtype=np.float64) * 0.125
        return vp.lanczos_from_spectrum(*vp.collapse_spectrum(fd, vp.continuum_p1(fd)), max_steps=260)

    l_dyad24 = dyad_lanc(24.0)
    _, ck_dyad24, _, _ = vp.krylov_evolution(l_dyad24, etas_a)
    l_dyad16 = dyad_lanc(16.0)
    _, ck_dyad16, _, _ = vp.krylov_evolution(l_dyad16, etas_a)

    f_del, w_del = vp.build_delaunay_test_spectrum(Lam=16.0, V=60, seed=702)
    l_del16 = vp.lanczos_from_spectrum(*vp.collapse_spectrum(f_del, w_del), max_steps=260)
    _, ck_del16, _, _ = vp.krylov_evolution(l_del16, etas_a)

    def dmv_lanc(th: float):
        L_max = vp.dmv_positivity_cutoff(th)
        Lam_nc = min(0.4 * L_max, 16.0)
        N_nc = int(round(Lam_nc / 0.25))
        f_nc = np.arange(-N_nc, N_nc + 1, dtype=np.float64) * 0.25
        w_nc = vp.continuum_p1(f_nc) * np.maximum(1.0 - (th * f_nc / 0.4) ** 2, 1e-12)
        return vp.lanczos_from_spectrum(*vp.collapse_spectrum(f_nc, w_nc), max_steps=260)

    l_dmv05 = dmv_lanc(0.05)
    _, ck_dmv05, _, _ = vp.krylov_evolution(l_dmv05, etas_a)
    fl1 = np.arange(-16, 17, dtype=np.float64)
    l_bare1 = vp.lanczos_from_spectrum(*vp.collapse_spectrum(fl1, vp.continuum_p1(fl1)), max_steps=180)
    _, ck_bare1, _, _ = vp.krylov_evolution(l_bare1, etas_a)

    ax_a1.plot(n_bn, bn_cont, color="black", lw=1.2, ls="--", label=r"Cont. $\frac{1}{2}\sqrt{n(n{+}1)}$")
    ax_a1.plot(n_bn, l_dyad24["b"][:20], color=PALETTE["purple"], lw=1.25, ls=":", label=r"Dyad ($\Lambda{=}24$)")
    ax_a1.plot(n_bn, l_dyad16["b"][:20], color=PALETTE["navy"], lw=1.4, label=r"Dyad ($\Lambda{=}16$)")
    ax_a1.plot(n_bn, l_del16["b"][:20], color=PALETTE["teal"], lw=1.15, ls="-.", label=r"Delaunay ($\Lambda{=}16$)")
    ax_a1.plot(n_bn, l_dmv05["b"][:20], color=PALETTE["amber"], lw=1.15, label=r"Fuzzy ($\Lambda{=}7.6$)")
    ax_a1.set_xlim(1, 20)
    ax_a1.set_ylim(0.0, 12.6)
    ax_a1.set_xticks([1, 5, 10, 15, 20])
    ax_a1.set_xlabel(r"Krylov rung $n$", labelpad=1.5)
    ax_a1.set_ylabel(r"$b_n$", labelpad=2.0)
    ax_a1.set_title(r"(a) Bandwidth-driven $b_n$ & $C_K$", pad=4)
    ax_a1.grid(True)
    ax_a1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor=PALETTE["light_gray"],
                 fontsize=4.65, handlelength=1.15, labelspacing=0.12)

    ax_a2.plot(etas_a, CK_cont, color="black", lw=1.25, ls="--", label="Continuum (266.7)")
    ax_a2.plot(etas_a, ck_dyad24, color=PALETTE["purple"], lw=1.25, ls=":", label=r"Dyad $\Lambda{=}24$ (74.4)")
    ax_a2.plot(etas_a, ck_dyad16, color=PALETTE["navy"], lw=1.45, label=r"Dyad $\Lambda{=}16$ (55.7)")
    ax_a2.plot(etas_a, ck_del16, color=PALETTE["teal"], lw=1.15, ls="-.", label=r"Delaunay $\Lambda{=}16$ (53.2)")
    ax_a2.plot(etas_a, ck_dmv05, color=PALETTE["amber"], lw=1.1, label=r"Fuzzy $\theta{=}0.05$ (30.2)")
    ax_a2.plot(etas_a, ck_bare1, color=PALETTE["crimson"], lw=1.0, ls=":", label=r"Bare $\delta{=}1$ (recurs)")
    ax_a2.annotate(
        "", xy=(6.24, 60.0), xytext=(6.24, 255.0),
        arrowprops=dict(arrowstyle="<->", color=PALETTE["navy"], lw=0.85),
    )
    ax_a2.text(
        4.85, 165.0,
        r"$4.79\times$ gap" + "\n" + r"($\Lambda{=}16$)",
        fontsize=4.8, color=PALETTE["navy"], ha="center",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.90),
    )
    ax_a2.set_xlim(0.0, 2.0 * math.pi + 0.14)
    ax_a2.set_ylim(-6.0, 285.0)
    ax_a2.set_xticks([0.0, math.pi, 2.0 * math.pi])
    ax_a2.set_xticklabels([r"$0$", r"$\pi$", r"$2\pi$"])
    ax_a2.set_xlabel(r"Boost rapidity $\eta$", labelpad=1.5)
    ax_a2.set_ylabel(r"$C_K^{(1)}(\eta)$", labelpad=2.0)
    ax_a2.grid(True)
    ax_a2.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor=PALETTE["light_gray"],
                 fontsize=4.55, handlelength=1.15, labelspacing=0.11)

    # Column 1 — Panel (b): Chirality blindness/escape & toy helicity-odd potential
    gs_b = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[1], height_ratios=[0.95, 1.15], hspace=0.45)
    ax_b1 = fig.add_subplot(gs_b[0])
    ax_b2 = fig.add_subplot(gs_b[1])

    M, phi0, beta = 6, 0.70, 0.8
    etas_b = np.linspace(0.0, 6.0, 121)
    hp = np.zeros((M, M), dtype=np.complex128); hp[0, 1] = hp[1, 0] = 1.0 / math.sqrt(2.0)
    hx = np.zeros((M, M), dtype=np.complex128); hx[1, 2] = hx[2, 1] = 1.0 / math.sqrt(2.0)
    Bp = (hp + 1j * hx) / math.sqrt(2.0)
    Hp, Hm = vp.build_kerr_H(+phi0, M), vp.build_kerr_H(-phi0, M)

    r_Bp_p = vp.operator_krylov_gibbs(Hp, Bp, beta, etas_b)
    r_Bp_m = vp.operator_krylov_gibbs(Hm, Bp, beta, etas_b)

    ax_b1.axhline(0.0, color=PALETTE["slate"], lw=1.1, ls="--", label=r"Real $P_0,h_+,h_\times$ ($\equiv 0$)")
    ax_b1.plot(etas_b, r_Bp_p["F"].imag, color=PALETTE["navy"], lw=1.4, label=r"Helicity $B_+$ ($+\phi$)")
    ax_b1.plot(etas_b, r_Bp_m["F"].imag, color=PALETTE["crimson"], lw=1.25, ls="-.", label=r"Helicity $B_+$ ($-\phi$)")
    ax_b1.set_xlim(0.0, 6.0)
    ax_b1.set_ylim(-0.22, 0.44)
    ax_b1.set_yticks([-0.2, 0.0, 0.2])
    ax_b1.set_xlabel(r"Rapidity $\eta$", labelpad=1.5)
    ax_b1.set_ylabel(r"$\mathrm{Im}\,F(\eta)$", labelpad=1.5)
    ax_b1.set_title(r"(b) Polarized KMS & odd split", pad=4)
    ax_b1.grid(True)
    ax_b1.legend(loc="upper center", ncol=1, frameon=True, framealpha=0.95, edgecolor=PALETTE["light_gray"],
                 fontsize=4.65, handlelength=1.15, labelspacing=0.12)

    kappa_odd = 0.35
    V_diag = np.diag(np.linspace(-1.0, 1.0, M) ** 2).astype(np.complex128)
    r_odd_p = vp.operator_krylov_gibbs(Hp + kappa_odd * V_diag, hp, beta, etas_b)
    r_odd_m = vp.operator_krylov_gibbs(Hm - kappa_odd * V_diag, hp, beta, etas_b)

    ax_b2.fill_between(etas_b, r_odd_m["CK"], r_odd_p["CK"], color=PALETTE["sky"], alpha=0.45)
    ax_b2.plot(etas_b, r_odd_p["CK"], color=PALETTE["teal"], lw=1.5, label=r"Toy $+\kappa V$ ($h_+$): $C_K^{(+)}$ (10.78)")
    ax_b2.plot(etas_b, r_odd_m["CK"], color=PALETTE["amber"], lw=1.4, label=r"Toy $-\kappa V$ ($h_+$): $C_K^{(-)}$ (5.45)")
    ax_b2.plot(etas_b, r_Bp_p["CK"], color=PALETTE["slate"], lw=1.1, ls="--",
               label=r"Pure $H^\top$: $C_K(B_+;\pm\phi)$")
    ax_b2.set_xlim(0.0, 6.0)
    ax_b2.set_ylim(-0.3, 12.8)
    ax_b2.set_yticks([0, 4, 8, 12])
    ax_b2.set_xlabel(r"Rapidity $\eta$", labelpad=1.5)
    ax_b2.set_ylabel(r"$C_K(\eta)$", labelpad=2.0)
    ax_b2.grid(True)
    ax_b2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor=PALETTE["light_gray"],
                 fontsize=4.65, handlelength=1.15, labelspacing=0.13)

    # Column 2 — Panel (c): Krylov-Dyson quadratic vs Gronwall exponential bound
    ax_c = fig.add_subplot(outer[2])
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

    L_pts = np.array([0.5, 1.0, 2.0, 4.0, 6.0, 8.0, 10.0])
    actual_errs = []
    for L_t in L_pts:
        sc = L_t / L_base
        Uf, Uc = np.eye(D_bulk, dtype=np.complex128), np.eye(H_red.shape[0], dtype=np.complex128)
        me = 0.0
        for Vm in V_mids:
            Vs = sc * Vm
            Uf = expm(-1j * dt * (H_bulk + B_port @ Vs @ B_port.conj().T)) @ Uf
            Uc = expm(-1j * dt * (H_red + B_red @ Vs @ B_red.conj().T)) @ Uc
            me = max(me, float(np.linalg.norm(B_port.conj().T @ Uf @ B_port - B_red.conj().T @ Uc @ B_red, ord=2)))
        actual_errs.append(me)

    L_smooth = np.linspace(0.0, 10.0, 150)
    kd_curve = eps_free * (1.0 + 2.0 * L_smooth + 0.5 * L_smooth * L_smooth)
    gr_curve = eps_free * np.exp(L_smooth)

    ax_c.semilogy(L_smooth, gr_curve, color=PALETTE["crimson"], lw=1.45, ls="--",
                  label="Gr\u00f6nwall $\\varepsilon e^L$")
    ax_c.semilogy(L_smooth, kd_curve, color=PALETTE["navy"], lw=1.6,
                  label=r"KD $\varepsilon(1{+}2L{+}L^2/2)$")
    ax_c.semilogy(L_pts, actual_errs, color=PALETTE["teal"], lw=1.35, marker="o", ms=3.3,
                  label=r"Actual $\|G_V{-}\widetilde{G}_V\|_2$")

    ax_c.annotate(
        "", xy=(9.85, kd_curve[-1] * 1.15), xytext=(9.85, gr_curve[-1] * 0.85),
        arrowprops=dict(arrowstyle="<->", color=PALETTE["crimson"], lw=0.9),
    )
    ax_c.text(8.15, 1.3e-9, r"$e^{10}/71{=}310\times$" + "\n(72$\\times$ slack)",
              fontsize=4.85, color=PALETTE["crimson"], ha="center",
              bbox=dict(boxstyle="round,pad=0.15", facecolor="white", edgecolor="none", alpha=0.95))
    ax_c.text(5.0, 1.35e-11, r"$\varepsilon_{\mathrm{free}} = 4.77{\times}10^{-12}$",
              fontsize=5.0, color=PALETTE["slate"], ha="center",
              bbox=dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor=PALETTE["light_gray"], alpha=0.94))

    ax_c.set_xlim(0.0, 10.45)
    ax_c.set_ylim(1.8e-12, 3.2e-7)
    ax_c.set_xticks([0, 2, 4, 6, 8, 10])
    ax_c.set_xlabel(r"Integrated bath action $L$", labelpad=1.5)
    ax_c.set_ylabel("Port operator-norm error / bound", labelpad=1.5)
    ax_c.set_title("(c) Krylov\u2013Dyson vs. Gr\u00f6nwall", pad=4)
    ax_c.grid(True, which="major")
    ax_c.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor=PALETTE["light_gray"],
                fontsize=4.85, handlelength=1.25, labelspacing=0.15)

    out = OUT_DIR / "fig2_krylov_microscope_and_chirality.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out.name}")


def make_fig3() -> None:
    """Figure 3: (a) Nested geodesic S^2 entropy-matched qubit proxy cancellation;
    (b) Raw AND normalized per-qubit center dissolution."""
    s5 = vp.verify_section_5()
    st2 = s5["r2d"]["stages"]
    st1 = s5["r1d"]["stages"]

    fig = plt.figure(figsize=(7.52, 2.75))
    gs = GridSpec(1, 2, width_ratios=[1.10, 1.04], wspace=0.33)

    # Panel (a): 2D Geodesic S^2(1) entropy-matched proxy
    ax1 = fig.add_subplot(gs[0, 0])
    xs = np.arange(4, dtype=np.float64)
    x_bare = [s["x_exp"] for s in st2]
    s_mat = [s["S_mat"] for s in st2]
    s_gen = [s["S_gen"] for s in st2]

    ax1.plot(xs, s_gen, color=PALETTE["navy"], lw=1.85, marker="D", ms=4.2,
             label=r"Generalized $S_{\mathrm{gen}}^{(r)} = 7.2547$ (flat)")
    ax1.plot(xs, x_bare, color=PALETTE["crimson"], lw=1.55, marker="o", ms=4.1,
             label=r"Bare area $\langle\hat{x}\rangle_r$ ($-2.771$)")
    ax1.plot(xs, s_mat, color=PALETTE["teal"], lw=1.55, marker="s", ms=4.1,
             label=r"Scalar Hodge $S_{\mathrm{matter}}^{(r)}$ ($+2.771$)")
    ax1.axhline(6.0, color=PALETTE["slate"], lw=0.85, ls=":", alpha=0.8)
    ax1.text(0.05, 6.22, r"$\langle\hat{x}\rangle_r + S_{\mathrm{matter}}^{(r)} = 6.000$ ($+H[g] = 1.255$)",
             fontsize=5.2, color=PALETTE["slate"])

    ax1.annotate("", xy=(3.09, x_bare[-1]), xytext=(3.09, x_bare[0]),
                 arrowprops=dict(arrowstyle="->", color=PALETTE["crimson"], lw=0.95))
    ax1.text(2.64, 4.40, r"$-2.771$", fontsize=5.6, color=PALETTE["crimson"], weight="bold")
    ax1.annotate("", xy=(3.19, s_mat[-1]), xytext=(3.19, s_mat[0]),
                 arrowprops=dict(arrowstyle="->", color=PALETTE["teal"], lw=0.95))
    ax1.text(2.64, 1.75, r"$+2.771$", fontsize=5.6, color=PALETTE["teal"], weight="bold")

    ax1.set_xlim(-0.22, 3.34)
    ax1.set_ylim(-0.30, 10.65)
    ax1.set_yticks([0, 2, 4, 6, 8, 10])
    ax1.set_xticks(xs)
    ax1.set_xticklabels([
        "$V{=}12$\n($N_{\\partial}{=}10$)",
        "$V{=}42$\n($N_{\\partial}{=}22$)",
        "$V{=}162$\n($N_{\\partial}{=}46$)",
        "$V{=}642$\n($N_{\\partial}{=}94$)",
    ], fontsize=6.5)
    ax1.set_ylabel("Entropy / area units")
    ax1.set_title(r"(a) $S^2(1)$ qubit proxy: $S_{\mathrm{gen}}$ cancellation", pad=5)
    ax1.grid(True)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96, edgecolor=PALETTE["light_gray"],
               fontsize=5.25, handlelength=1.35, labelspacing=0.17)

    # Panel (b): Raw & Normalized center dissolution
    ax2 = fig.add_subplot(gs[0, 1])
    c2_raw = [s["comm_norm"] for s in st2]
    c1_raw = [s["comm_norm"] for s in st1]
    c2_nrm = [s["comm_norm_normed"] for s in st2]
    c1_nrm = [s["comm_norm_normed"] for s in st1]

    ax2.plot(xs, c2_raw, color=PALETTE["navy"], lw=1.65, marker="o", ms=4.2,
             label=r"2D $S^2$ raw ($\|\mathcal{O}_r\|{=}N_{\mathrm{tail}}$)")
    ax2.plot(xs, c1_raw, color=PALETTE["teal"], lw=1.45, ls="--", marker="s", ms=3.9,
             label=r"1D ring raw ($\|\mathcal{O}_r\|{=}N_{\mathrm{tail}}$)")
    ax2.plot(xs, c2_nrm, color=PALETTE["crimson"], lw=1.25, ls="-.", marker="^", ms=3.6,
             label=r"2D $S^2$ normalized ($/\|\mathcal{O}_r\|$)")
    ax2.plot(xs, c1_nrm, color=PALETTE["amber"], lw=1.25, ls=":", marker="D", ms=3.3,
             label=r"1D ring normalized ($/\|\mathcal{O}_r\|$)")

    ax2.text(2.90, c2_raw[-1] + 0.35, f"{c2_raw[-1]:.2f}", fontsize=5.8, color=PALETTE["navy"], ha="center", weight="bold")
    ax2.text(2.90, c1_raw[-1] + 0.35, f"{c1_raw[-1]:.2f}", fontsize=5.8, color=PALETTE["teal"], ha="center", weight="bold")
    ax2.text(2.85, c2_nrm[-1] - 0.68, f"{c2_nrm[-1]:.2f}", fontsize=5.4, color=PALETTE["crimson"], ha="center")
    ax2.text(2.85, c1_nrm[-1] + 0.36, f"{c1_nrm[-1]:.2f}", fontsize=5.4, color=PALETTE["amber"], ha="center")

    ax2.set_xlim(-0.22, 3.24)
    ax2.set_ylim(-0.45, 11.4)
    ax2.set_xticks(xs)
    ax2.set_xticklabels([r"$r=0$", r"$r=1$", r"$r=2$", r"$r=3$"])
    ax2.set_xlabel("UV refinement stage $r$")
    ax2.set_ylabel(r"Commutator norm (raw & $/\|\mathcal{O}_r\|_{\mathrm{op}}$)")
    ax2.set_title("(b) Center dissolution: raw vs. normalized", pad=5)
    ax2.grid(True)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor=PALETTE["light_gray"],
               fontsize=5.0, handlelength=1.35, labelspacing=0.16)

    out = OUT_DIR / "fig3_hodge_s2_crossed_product_refinement.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out.name}")


def main() -> None:
    configure_style()
    make_fig1()
    make_fig2()
    make_fig3()


if __name__ == "__main__":
    main()
