/-
  CrossedProductKrylovHorizons.lean
  =================================
  Standalone, zero-Mathlib, zero-sorry, zero-custom-axiom Lean 4.36.0
  formalization of the exact finite-dimensional and rational algebraic
  identities underlying:
    "Modular Crossed-Product Dressing, Horizon Shear Recurrence,
     and Polarized Krylov Probes of Discrete Black-Hole Horizons"

  Scope note (analytic/numerical results vs. machine-checked algebra):
  This script certifies strictly the discrete, finite-dimensional, and exact
  rational/complex-rational algebraic identities listed below (12 theorems).
  Transcendental functions (sech, cos, exp, ln), continuum integrals,
  Araki-Woods ITPFI factor classification, and floating-point Lanczos/Hodge
  benchmarks are proved analytically in the manuscript and checked numerically
  by the companion script verify_paper.py.

  Theorem index:
    1.  thm01_iterated_ad_bare_invariance
        General-n Q-matrix all-orders invariance ad_{X+K}^k(B) = ad_X^k(B).
    2.  thm02_dressing_sign_table
        Complete apples-to-apples 6-entry commutator table for B_+, X, B_-
        against both q_N = x + K_N and q = x on Q x Bool.
    3.  thm03_commensurability_and_irrationality
        Arbitrary-N rational commensurability sub-lattice & constructive
        irrationality of sqrt(2) and golden ratio phi.
    4.  thm04_exact_sine_correlator_factorization
        Exact 2x2 KMS trace pairings (W_+, W_-, and S_1 = s X),
        strict contraction |r_pm| < 1, and theta = pi/2 counterexample.
    5.  thm05_modular_centered_seminorm_unbounded_rat
        Exact optimal centering inf_c max_sigma |c_0 + sum sigma_j lam_j - c|
        and Omega(N) divergence over arbitrary positive rationals lam_min > 0.
    6.  thm06_su11_commutator_and_rational_hyperbolic
        Exact su(1,1) ladder commutator and non-vacuous rational hyperbolic
        identities c^2 - s^2 = 1 and (t^4 + 1)/(2t^2) - 1 = 2 s^2.
    7.  thm07_general_n_single_port_and_real_shear_blindness
        General-n Q[i]-matrix transposition invariance for real rank-1 ports
        and all-orders k >= 0 KMS-weighted moments of real-symmetric shears
        (for arbitrary commuting weight matrix D), plus 2x2 complex-|0> counterexample.
    8.  thm08_rank2_helicity_escape_and_jacobi_flip
        General-n KMS identity for (B_+ | [H, B_+])_D, all-orders odd-moment flip
        under H -> H^T, 3x3 Peierls non-vanishing witness, and Jacobi reflection -S T S.
    9.  thm09_volterra_resolvent_and_kd_bound
        General-n algebraic 4-term Volterra-Dyson resolvent identity
        G_V - G_Vt = D0 - D0 V G_Vt - G_V V D0 + G_V V D0 V G_Vt,
        plus rational degree-4 Taylor bound (L >= 4) and 2^m bound (m in Z_{>=5}).
   10.  thm10_dmv_positivity_cutoff_exact
        Strict monotonicity and sharp iff O(theta^2) cutoff P(l) <= 0 <-> q <= p l(l+1).
   11.  thm11_dyadic_grid_trace_compatibility
        Multi-point finite-sum dyadic-grid half-cell splitting, both +s and -s shift
        re-indexing, and exact 2-branch shifted trace compatibility over Q.
   12.  thm12_center_dissolution_and_resonance
        Exact 2x2 center dissolution criterion [diag(u0, u1), |0><1|] = 0 <-> u0 = u1
        (all four matrix entries explicitly certified).
-/

namespace CrossedProductKrylovHorizons

-- ============================================================================
-- SECTION 0: SHARED EXACT RATIONAL (Q) & COMPLEX-RATIONAL (Q[i]) PRIMITIVES
-- ============================================================================

/-- Exact complex rationals Q[i]. -/
structure CRat where
  re : Rat
  im : Rat
  deriving DecidableEq

def CRat.zero : CRat := ⟨0, 0⟩
def CRat.one : CRat := ⟨1, 0⟩
def CRat.I : CRat := ⟨0, 1⟩
def CRat.ofRat (r : Rat) : CRat := ⟨r, 0⟩
def CRat.add (z w : CRat) : CRat := ⟨z.re + w.re, z.im + w.im⟩
def CRat.sub (z w : CRat) : CRat := ⟨z.re - w.re, z.im - w.im⟩
def CRat.neg (z : CRat) : CRat := ⟨-z.re, -z.im⟩
def CRat.conj (z : CRat) : CRat := ⟨z.re, -z.im⟩
def CRat.mul (z w : CRat) : CRat :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

private theorem crat_add_zero (z : CRat) : CRat.add z CRat.zero = z := by
  cases z; simp [CRat.add, CRat.zero]; constructor <;> grind

private theorem crat_zero_add (z : CRat) : CRat.add CRat.zero z = z := by
  cases z; simp [CRat.add, CRat.zero]; constructor <;> grind

private theorem crat_add_comm (a b : CRat) : CRat.add a b = CRat.add b a := by
  cases a; cases b; simp [CRat.add]; constructor <;> grind

private theorem crat_add_assoc (a b c : CRat) :
    CRat.add (CRat.add a b) c = CRat.add a (CRat.add b c) := by
  cases a; cases b; cases c; simp [CRat.add]; constructor <;> grind

private theorem crat_sub_eq_add_neg (a b : CRat) :
    CRat.sub a b = CRat.add a (CRat.neg b) := by
  cases a; cases b; simp [CRat.sub, CRat.add, CRat.neg]; constructor <;> grind

private theorem crat_neg_zero : CRat.neg CRat.zero = CRat.zero := by
  simp [CRat.neg, CRat.zero]

private theorem crat_neg_neg (a : CRat) : CRat.neg (CRat.neg a) = a := by
  cases a; simp [CRat.neg]

private theorem crat_neg_add (a b : CRat) :
    CRat.neg (CRat.add a b) = CRat.add (CRat.neg a) (CRat.neg b) := by
  cases a; cases b; simp [CRat.neg, CRat.add]; constructor <;> grind

private theorem crat_neg_sub (a b : CRat) :
    CRat.neg (CRat.sub a b) = CRat.sub b a := by
  cases a; cases b; simp [CRat.neg, CRat.sub]; constructor <;> grind

private theorem crat_mul_comm (a b : CRat) : CRat.mul a b = CRat.mul b a := by
  cases a; cases b; simp [CRat.mul]; constructor <;> grind

private theorem crat_mul_assoc (a b c : CRat) :
    CRat.mul (CRat.mul a b) c = CRat.mul a (CRat.mul b c) := by
  cases a; cases b; cases c; simp [CRat.mul]; constructor <;> grind

private theorem crat_mul_add (a b c : CRat) :
    CRat.mul a (CRat.add b c) = CRat.add (CRat.mul a b) (CRat.mul a c) := by
  cases a; cases b; cases c; simp [CRat.mul, CRat.add]; constructor <;> grind

private theorem crat_add_mul (a b c : CRat) :
    CRat.mul (CRat.add a b) c = CRat.add (CRat.mul a c) (CRat.mul b c) := by
  cases a; cases b; cases c; simp [CRat.mul, CRat.add]; constructor <;> grind

private theorem crat_mul_sub (a b c : CRat) :
    CRat.mul a (CRat.sub b c) = CRat.sub (CRat.mul a b) (CRat.mul a c) := by
  cases a; cases b; cases c; simp [CRat.mul, CRat.sub]; constructor <;> grind

private theorem crat_sub_mul (a b c : CRat) :
    CRat.mul (CRat.sub a b) c = CRat.sub (CRat.mul a c) (CRat.mul b c) := by
  cases a; cases b; cases c; simp [CRat.mul, CRat.sub]; constructor <;> grind

private theorem crat_mul_neg (a b : CRat) :
    CRat.mul a (CRat.neg b) = CRat.neg (CRat.mul a b) := by
  cases a; cases b; simp [CRat.mul, CRat.neg]; constructor <;> grind

private theorem crat_neg_mul (a b : CRat) :
    CRat.mul (CRat.neg a) b = CRat.neg (CRat.mul a b) := by
  cases a; cases b; simp [CRat.mul, CRat.neg]; constructor <;> grind

private theorem crat_mul_one (a : CRat) : CRat.mul a CRat.one = a := by
  cases a; simp [CRat.mul, CRat.one]; constructor <;> grind

private theorem crat_one_mul (a : CRat) : CRat.mul CRat.one a = a := by
  cases a; simp [CRat.mul, CRat.one]; constructor <;> grind

private theorem crat_mul_zero (a : CRat) : CRat.mul a CRat.zero = CRat.zero := by
  cases a; simp [CRat.mul, CRat.zero]; constructor <;> grind

private theorem crat_zero_mul (a : CRat) : CRat.mul CRat.zero a = CRat.zero := by
  cases a; simp [CRat.mul, CRat.zero]; constructor <;> grind

private theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  cases q with
  | mk' num den nz red =>
    exact Eq.trans Rat.mk_eq_divInt (Rat.divInt_eq_div num (den : Int))

private theorem rat_num_pos_of_pos {q : Rat} (hq : 0 < q) : 0 < q.num := by
  have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.le_of_lt hq)
  by_cases h0 : q.num = 0
  · have hq0 : q = 0 := by
      have hd := rat_eq_num_div_den q
      rw [h0] at hd
      grind
    grind
  · omega

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (a⁻¹ * (a * b)) * b⁻¹ = 0 := by rw [hab]; grind
  have h2 : a⁻¹ * (a * b) = (a⁻¹ * a) * b := by grind
  rw [h2, Rat.inv_mul_cancel a ha] at h1
  have h3 : 1 * b * b⁻¹ = b * b⁻¹ := by grind
  rw [h3, Rat.mul_inv_cancel b hb] at h1
  grind

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_mul_inv (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := rat_mul_ne_zero ha hb
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    calc
      (a * b) * (b⁻¹ * a⁻¹) = a * ((b * b⁻¹) * a⁻¹) := by grind
      _ = a * (1 * a⁻¹) := by rw [Rat.mul_inv_cancel b hb]
      _ = a * a⁻¹ := by grind
      _ = 1 := Rat.mul_inv_cancel a ha
  calc
    (a * b)⁻¹ = (a * b)⁻¹ * 1 := by grind
    _ = (a * b)⁻¹ * ((a * b) * (b⁻¹ * a⁻¹)) := by rw [h1]
    _ = ((a * b)⁻¹ * (a * b)) * (b⁻¹ * a⁻¹) := by grind
    _ = 1 * (b⁻¹ * a⁻¹) := by rw [Rat.inv_mul_cancel (a * b) hab]
    _ = b⁻¹ * a⁻¹ := by grind

/-- Exact rational absolute value. -/
def absRat (x : Rat) : Rat := if x < 0 then -x else x

private theorem crat_conj_add (a b : CRat) :
    CRat.conj (CRat.add a b) = CRat.add (CRat.conj a) (CRat.conj b) := by
  cases a; cases b; simp [CRat.conj, CRat.add]; grind

private theorem crat_conj_sub (a b : CRat) :
    CRat.conj (CRat.sub a b) = CRat.sub (CRat.conj a) (CRat.conj b) := by
  cases a; cases b; simp [CRat.conj, CRat.sub]; grind

private theorem crat_conj_mul (a b : CRat) :
    CRat.conj (CRat.mul a b) = CRat.mul (CRat.conj a) (CRat.conj b) := by
  cases a; cases b; simp [CRat.conj, CRat.mul]; constructor <;> grind

/-- Finite sum over Q. -/
def sumRat : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumRat n f + f n

private theorem sumRat_congr (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    sumRat n f = sumRat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRat]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRat_zero (n : Nat) : sumRat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRat, ih]; grind

private theorem sumRat_add (n : Nat) (f g : Nat → Rat) :
    sumRat n (fun i => f i + g i) = sumRat n f + sumRat n g := by
  induction n with
  | zero => simp [sumRat]; grind
  | succ k ih => simp only [sumRat, ih]; grind

private theorem sumRat_sub (n : Nat) (f g : Nat → Rat) :
    sumRat n (fun i => f i - g i) = sumRat n f - sumRat n g := by
  induction n with
  | zero => simp [sumRat]; grind
  | succ k ih => simp only [sumRat, ih]; grind

private theorem sumRat_mul_left (n : Nat) (a : Rat) (f : Nat → Rat) :
    sumRat n (fun i => a * f i) = a * sumRat n f := by
  induction n with
  | zero => simp [sumRat]
  | succ k ih => simp only [sumRat, ih]; grind

private theorem sumRat_mul_right (n : Nat) (f : Nat → Rat) (a : Rat) :
    sumRat n (fun i => f i * a) = sumRat n f * a := by
  induction n with
  | zero => simp [sumRat]
  | succ k ih => simp only [sumRat, ih]; grind

private theorem sumRat_swap (m n : Nat) (f : Nat → Nat → Rat) :
    sumRat m (fun i => sumRat n (fun j => f i j))
    = sumRat n (fun j => sumRat m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumRat, sumRat_zero]
  | succ k ih => simp only [sumRat]; rw [ih, ← sumRat_add]

/-- Finite sum over Q[i]. -/
def sumCRat : Nat → (Nat → CRat) → CRat
  | 0, _ => CRat.zero
  | n + 1, f => CRat.add (sumCRat n f) (f n)

private theorem sumCRat_congr (n : Nat) (f g : Nat → CRat) (h : ∀ i, i < n → f i = g i) :
    sumCRat n f = sumCRat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumCRat]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumCRat_zero (n : Nat) : sumCRat n (fun _ => CRat.zero) = CRat.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumCRat, ih, crat_add_zero]

private theorem sumCRat_add (n : Nat) (f g : Nat → CRat) :
    sumCRat n (fun i => CRat.add (f i) (g i)) = CRat.add (sumCRat n f) (sumCRat n g) := by
  induction n with
  | zero => simp [sumCRat, crat_add_zero]
  | succ k ih =>
    simp only [sumCRat, ih]
    cases sumCRat k f; cases sumCRat k g; cases f k; cases g k
    simp [CRat.add]; constructor <;> grind

private theorem sumCRat_sub (n : Nat) (f g : Nat → CRat) :
    sumCRat n (fun i => CRat.sub (f i) (g i)) = CRat.sub (sumCRat n f) (sumCRat n g) := by
  induction n with
  | zero => simp [sumCRat, CRat.sub, CRat.zero]; grind
  | succ k ih =>
    simp only [sumCRat, ih]
    cases sumCRat k f; cases sumCRat k g; cases f k; cases g k
    simp [CRat.add, CRat.sub]; constructor <;> grind

private theorem sumCRat_neg (n : Nat) (f : Nat → CRat) :
    sumCRat n (fun i => CRat.neg (f i)) = CRat.neg (sumCRat n f) := by
  induction n with
  | zero => simp [sumCRat, crat_neg_zero]
  | succ k ih => simp only [sumCRat, ih, crat_neg_add]

private theorem sumCRat_mul_left (n : Nat) (a : CRat) (f : Nat → CRat) :
    sumCRat n (fun i => CRat.mul a (f i)) = CRat.mul a (sumCRat n f) := by
  induction n with
  | zero => simp [sumCRat, crat_mul_zero]
  | succ k ih => simp only [sumCRat, ih, crat_mul_add]

private theorem sumCRat_mul_right (n : Nat) (f : Nat → CRat) (a : CRat) :
    sumCRat n (fun i => CRat.mul (f i) a) = CRat.mul (sumCRat n f) a := by
  induction n with
  | zero => simp [sumCRat, crat_zero_mul]
  | succ k ih => simp only [sumCRat, ih, crat_add_mul]

private theorem sumCRat_conj (n : Nat) (f : Nat → CRat) :
    CRat.conj (sumCRat n f) = sumCRat n (fun i => CRat.conj (f i)) := by
  induction n with
  | zero => simp [sumCRat, CRat.conj, CRat.zero]
  | succ k ih => simp only [sumCRat, crat_conj_add, ih]

private theorem sumCRat_swap (m n : Nat) (f : Nat → Nat → CRat) :
    sumCRat m (fun i => sumCRat n (fun j => f i j))
    = sumCRat n (fun j => sumCRat m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumCRat, sumCRat_zero]
  | succ k ih => simp only [sumCRat]; rw [ih, ← sumCRat_add]

/-- General n x n matrix operations over Q[i]. -/
def matAddC (A B : Nat → Nat → CRat) : Nat → Nat → CRat := fun i j => CRat.add (A i j) (B i j)
def matSubC (A B : Nat → Nat → CRat) : Nat → Nat → CRat := fun i j => CRat.sub (A i j) (B i j)
def matNegC (A : Nat → Nat → CRat) : Nat → Nat → CRat := fun i j => CRat.neg (A i j)
def matTransC (A : Nat → Nat → CRat) : Nat → Nat → CRat := fun i j => A j i
def matDagC (A : Nat → Nat → CRat) : Nat → Nat → CRat := fun i j => CRat.conj (A j i)
def matIdC : Nat → Nat → CRat := fun i j => if i = j then CRat.one else CRat.zero
def matMulC (n : Nat) (A B : Nat → Nat → CRat) : Nat → Nat → CRat :=
  fun i j => sumCRat n (fun k => CRat.mul (A i k) (B k j))
def matCommC (n : Nat) (A B : Nat → Nat → CRat) : Nat → Nat → CRat :=
  matSubC (matMulC n A B) (matMulC n B A)
def matTrC (n : Nat) (A : Nat → Nat → CRat) : CRat :=
  sumCRat n (fun i => A i i)
def matPowC (n : Nat) (A : Nat → Nat → CRat) : Nat → (Nat → Nat → CRat)
  | 0 => matIdC
  | k + 1 => matMulC n A (matPowC n A k)
def iterAdC (n : Nat) (H : Nat → Nat → CRat) : Nat → (Nat → Nat → CRat) → (Nat → Nat → CRat)
  | 0, B => B
  | k + 1, B => matCommC n H (iterAdC n H k B)

private theorem matMulC_congr (n : Nat) (A1 A2 B1 B2 : Nat → Nat → CRat)
    (hA : ∀ i j, i < n → j < n → A1 i j = A2 i j)
    (hB : ∀ i j, i < n → j < n → B1 i j = B2 i j)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    matMulC n A1 B1 i j = matMulC n A2 B2 i j := by
  simp only [matMulC]
  apply sumCRat_congr
  intro k hk
  rw [hA i k hi hk, hB k j hk hj]

private theorem matMulC_assoc (n : Nat) (A B C : Nat → Nat → CRat) (i j : Nat) :
    matMulC n (matMulC n A B) C i j = matMulC n A (matMulC n B C) i j := by
  simp only [matMulC]
  have hL : sumCRat n (fun k => CRat.mul (sumCRat n (fun l => CRat.mul (A i l) (B l k))) (C k j))
      = sumCRat n (fun k => sumCRat n (fun l => CRat.mul (CRat.mul (A i l) (B l k)) (C k j))) := by
    apply sumCRat_congr; intro k _; rw [← sumCRat_mul_right]
  have hR : sumCRat n (fun l => CRat.mul (A i l) (sumCRat n (fun k => CRat.mul (B l k) (C k j))))
      = sumCRat n (fun l => sumCRat n (fun k => CRat.mul (A i l) (CRat.mul (B l k) (C k j)))) := by
    apply sumCRat_congr; intro l _; rw [← sumCRat_mul_left]
  rw [hL, hR, sumCRat_swap]
  apply sumCRat_congr; intro l _
  apply sumCRat_congr; intro k _
  exact crat_mul_assoc (A i l) (B l k) (C k j)

private theorem matMulC_trans (n : Nat) (A B : Nat → Nat → CRat) (i j : Nat) :
    matTransC (matMulC n A B) i j = matMulC n (matTransC B) (matTransC A) i j := by
  simp only [matTransC, matMulC]
  apply sumCRat_congr; intro k _
  exact crat_mul_comm (A j k) (B k i)

private theorem matMulC_dag (n : Nat) (A B : Nat → Nat → CRat) (i j : Nat) :
    matDagC (matMulC n A B) i j = matMulC n (matDagC B) (matDagC A) i j := by
  simp only [matDagC, matMulC, sumCRat_conj]
  apply sumCRat_congr; intro k _
  rw [crat_conj_mul, crat_mul_comm]

private theorem matMulC_id_right (n : Nat) (A : Nat → Nat → CRat) (i j : Nat) (hj : j < n) :
    matMulC n A matIdC i j = A i j := by
  simp only [matMulC, matIdC]
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumCRat]
    by_cases hmj : m = j
    · subst hmj
      have hzero : sumCRat m (fun k => CRat.mul (A i k) (if k = m then CRat.one else CRat.zero))
          = CRat.zero := by
        have h1 : sumCRat m (fun k => CRat.mul (A i k) (if k = m then CRat.one else CRat.zero))
            = sumCRat m (fun _ => CRat.zero) := by
          apply sumCRat_congr; intro k hk
          have hne : k ≠ m := by omega
          simp [hne, crat_mul_zero]
        rw [h1, sumCRat_zero]
      simp [hzero, crat_mul_one, crat_zero_add]
    · have hj2 : j < m := by omega
      rw [ih hj2]
      simp [hmj, crat_mul_zero, crat_add_zero]

private theorem matMulC_id_left (n : Nat) (A : Nat → Nat → CRat) (i j : Nat) (hi : i < n) :
    matMulC n matIdC A i j = A i j := by
  have h1 : matMulC n matIdC A i j = matTransC (matMulC n (matTransC A) matIdC) i j := by
    rw [matMulC_trans]
    simp only [matTransC, matMulC, matIdC]
    apply sumCRat_congr; intro k _
    by_cases hik : i = k
    · subst hik; simp [crat_one_mul]
    · have hki : k ≠ i := fun h => hik h.symm
      simp [hik, hki, crat_zero_mul]
  rw [h1]
  simp only [matTransC]
  exact matMulC_id_right n (matTransC A) j i hi

private theorem matPowC_succ_right (n : Nat) (A : Nat → Nat → CRat) (k i j : Nat)
    (hi : i < n) (hj : j < n) :
    matPowC n A (k + 1) i j = matMulC n (matPowC n A k) A i j := by
  induction k generalizing i with
  | zero =>
    simp only [matPowC]
    rw [matMulC_id_right n A i j hj, matMulC_id_left n A i j hi]
  | succ m ih =>
    have hstep : matMulC n A (matPowC n A (m + 1)) i j
        = matMulC n A (matMulC n (matPowC n A m) A) i j := by
      simp only [matMulC]
      apply sumCRat_congr; intro l hl
      rw [ih l hl]; rfl
    change matMulC n A (matPowC n A (m + 1)) i j = matMulC n (matMulC n A (matPowC n A m)) A i j
    rw [hstep, matMulC_assoc]

private theorem matTrC_trans (n : Nat) (A : Nat → Nat → CRat) :
    matTrC n (matTransC A) = matTrC n A := rfl

private theorem matTrC_dag (n : Nat) (A : Nat → Nat → CRat) :
    matTrC n (matDagC A) = CRat.conj (matTrC n A) := by
  simp only [matTrC, matDagC, sumCRat_conj]

private theorem matTrC_mul_comm (n : Nat) (A B : Nat → Nat → CRat) :
    matTrC n (matMulC n A B) = matTrC n (matMulC n B A) := by
  simp only [matTrC, matMulC]
  rw [sumCRat_swap]
  apply sumCRat_congr; intro j _
  apply sumCRat_congr; intro i _
  exact crat_mul_comm (A i j) (B j i)

private theorem matTrC_neg (n : Nat) (A : Nat → Nat → CRat) :
    matTrC n (matNegC A) = CRat.neg (matTrC n A) := by
  simp only [matTrC, matNegC, sumCRat_neg]

private theorem matTrC_sub (n : Nat) (A B : Nat → Nat → CRat) :
    matTrC n (matSubC A B) = CRat.sub (matTrC n A) (matTrC n B) := by
  simp only [matTrC, matSubC, sumCRat_sub]

private theorem matTrC_add (n : Nat) (A B : Nat → Nat → CRat) :
    matTrC n (matAddC A B) = CRat.add (matTrC n A) (matTrC n B) := by
  simp only [matTrC, matAddC, sumCRat_add]

private theorem matCommC_trans (n : Nat) (A B : Nat → Nat → CRat) (i j : Nat) :
    matTransC (matCommC n A B) i j = matCommC n (matTransC B) (matTransC A) i j := by
  simp only [matTransC, matCommC, matSubC]
  have h1 := matMulC_trans n A B i j
  have h2 := matMulC_trans n B A i j
  simp only [matTransC] at h1 h2
  rw [h1, h2]

private theorem matCommC_neg_swap (n : Nat) (A B : Nat → Nat → CRat) (i j : Nat) :
    matCommC n A B i j = CRat.neg (matCommC n B A i j) := by
  simp only [matCommC, matSubC, crat_neg_sub]

private theorem matCommC_neg_right (n : Nat) (A B : Nat → Nat → CRat) (i j : Nat) :
    matCommC n A (matNegC B) i j = CRat.neg (matCommC n A B i j) := by
  simp only [matCommC, matSubC, matMulC, matNegC]
  have h1 : sumCRat n (fun k => CRat.mul (A i k) (CRat.neg (B k j)))
      = CRat.neg (sumCRat n (fun k => CRat.mul (A i k) (B k j))) := by
    rw [← sumCRat_neg]; apply sumCRat_congr; intro k _; exact crat_mul_neg _ _
  have h2 : sumCRat n (fun k => CRat.mul (CRat.neg (B i k)) (A k j))
      = CRat.neg (sumCRat n (fun k => CRat.mul (B i k) (A k j))) := by
    rw [← sumCRat_neg]; apply sumCRat_congr; intro k _; exact crat_neg_mul _ _
  rw [h1, h2]
  cases sumCRat n (fun k => CRat.mul (A i k) (B k j))
  cases sumCRat n (fun k => CRat.mul (B i k) (A k j))
  simp [CRat.sub, CRat.neg]; constructor <;> grind

-- ============================================================================
-- SECTION 1: MODULAR CROSSED-PRODUCT BOOST FLOW & RECURRENCE TAXONOMY
-- ============================================================================

/-- General n x n rational matrix operations for Theorem 1(1). -/
def matAddQ (A B : Nat → Nat → Rat) : Nat → Nat → Rat := fun i j => A i j + B i j
def matSubQ (A B : Nat → Nat → Rat) : Nat → Nat → Rat := fun i j => A i j - B i j
def matMulQ (n : Nat) (A B : Nat → Nat → Rat) : Nat → Nat → Rat :=
  fun i j => sumRat n (fun k => A i k * B k j)
def matCommQ (n : Nat) (A B : Nat → Nat → Rat) : Nat → Nat → Rat :=
  matSubQ (matMulQ n A B) (matMulQ n B A)
def iterAdQ (n : Nat) (H : Nat → Nat → Rat) : Nat → (Nat → Nat → Rat) → (Nat → Nat → Rat)
  | 0, B => B
  | k + 1, B => matCommQ n H (iterAdQ n H k B)

private theorem matMulQ_assoc (n : Nat) (A B C : Nat → Nat → Rat) (i j : Nat) :
    matMulQ n (matMulQ n A B) C i j = matMulQ n A (matMulQ n B C) i j := by
  simp only [matMulQ]
  have hL : sumRat n (fun k => sumRat n (fun l => A i l * B l k) * C k j)
      = sumRat n (fun k => sumRat n (fun l => (A i l * B l k) * C k j)) := by
    apply sumRat_congr; intro k _; rw [← sumRat_mul_right]
  have hR : sumRat n (fun l => A i l * sumRat n (fun k => B l k * C k j))
      = sumRat n (fun l => sumRat n (fun k => A i l * (B l k * C k j))) := by
    apply sumRat_congr; intro l _; rw [← sumRat_mul_left]
  rw [hL, hR, sumRat_swap]
  apply sumRat_congr; intro l _; apply sumRat_congr; intro k _; grind

private theorem matCommQ_add_left (n : Nat) (A B C : Nat → Nat → Rat) (i j : Nat) :
    matCommQ n (matAddQ A B) C i j = matCommQ n A C i j + matCommQ n B C i j := by
  simp only [matCommQ, matSubQ, matMulQ, matAddQ]
  have h1 : sumRat n (fun k => (A i k + B i k) * C k j)
      = sumRat n (fun k => A i k * C k j) + sumRat n (fun k => B i k * C k j) := by
    rw [← sumRat_add]; apply sumRat_congr; intro k _; grind
  have h2 : sumRat n (fun k => C i k * (A k j + B k j))
      = sumRat n (fun k => C i k * A k j) + sumRat n (fun k => C i k * B k j) := by
    rw [← sumRat_add]; apply sumRat_congr; intro k _; grind
  grind

private theorem matCommQ_congr_right (n : Nat) (A B1 B2 : Nat → Nat → Rat)
    (hB : ∀ i j, i < n → j < n → B1 i j = B2 i j) (i j : Nat) (hi : i < n) (hj : j < n) :
    matCommQ n A B1 i j = matCommQ n A B2 i j := by
  simp only [matCommQ, matSubQ, matMulQ]
  have h1 : sumRat n (fun k => A i k * B1 k j) = sumRat n (fun k => A i k * B2 k j) := by
    apply sumRat_congr; intro k hk; rw [hB k j hk hj]
  have h2 : sumRat n (fun k => B1 i k * A k j) = sumRat n (fun k => B2 i k * A k j) := by
    apply sumRat_congr; intro k hk; rw [hB i k hi hk]
  grind

private theorem matCommQ_jacobi_zero (n : Nat) (K X Y : Nat → Nat → Rat)
    (hKX : ∀ i j, i < n → j < n → matCommQ n K X i j = 0)
    (hKY : ∀ i j, i < n → j < n → matCommQ n K Y i j = 0)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    matCommQ n K (matCommQ n X Y) i j = 0 := by
  have hmul : ∀ A B : Nat → Nat → Rat,
      (∀ r c, r < n → c < n → matCommQ n K A r c = 0) →
      (∀ r c, r < n → c < n → matCommQ n K B r c = 0) →
      matMulQ n K (matMulQ n A B) i j = matMulQ n (matMulQ n A B) K i j := by
    intro A B hKA hKB
    rw [← matMulQ_assoc]
    have h1 : matMulQ n (matMulQ n K A) B i j = matMulQ n (matMulQ n A K) B i j := by
      simp only [matMulQ]
      apply sumRat_congr; intro k hk
      have h0 := hKA i k hi hk
      simp only [matCommQ, matSubQ] at h0
      have heq : matMulQ n K A i k = matMulQ n A K i k := by grind
      simp only [matMulQ] at heq
      rw [heq]
    rw [h1, matMulQ_assoc]
    have h2 : matMulQ n A (matMulQ n K B) i j = matMulQ n A (matMulQ n B K) i j := by
      simp only [matMulQ]
      apply sumRat_congr; intro k hk
      have h0 := hKB k j hk hj
      simp only [matCommQ, matSubQ] at h0
      have heq : matMulQ n K B k j = matMulQ n B K k j := by grind
      simp only [matMulQ] at heq
      rw [heq]
    rw [h2, ← matMulQ_assoc]
  have hXY := hmul X Y hKX hKY
  have hYX := hmul Y X hKY hKX
  simp only [matCommQ, matSubQ, matMulQ] at hXY hYX ⊢
  have hL : sumRat n (fun k => K i k * (sumRat n (fun l => X k l * Y l j) - sumRat n (fun l => Y k l * X l j)))
      = sumRat n (fun k => K i k * sumRat n (fun l => X k l * Y l j))
        - sumRat n (fun k => K i k * sumRat n (fun l => Y k l * X l j)) := by
    rw [← sumRat_sub]; apply sumRat_congr; intro k _; grind
  have hR : sumRat n (fun k => (sumRat n (fun l => X i l * Y l k) - sumRat n (fun l => Y i l * X l k)) * K k j)
      = sumRat n (fun k => sumRat n (fun l => X i l * Y l k) * K k j)
        - sumRat n (fun k => sumRat n (fun l => Y i l * X l k) * K k j) := by
    rw [← sumRat_sub]; apply sumRat_congr; intro k _; grind
  grind

/-- Theorem 1 (Bare-Area All-Orders Iterated Commutator Invariance, Theorem 1(1) in prose):
    For any n x n rational matrices X, K, B with [K, X] = 0 and [K, B] = 0:
      (i)  [K, ad_X^k(B)] = 0 for all k >= 0,
      (ii) ad_{X + K}^k(B) = ad_X^k(B) for all k >= 0. -/
theorem thm01_iterated_ad_bare_invariance
    (n : Nat) (X K B : Nat → Nat → Rat)
    (hKX : ∀ i j, i < n → j < n → matCommQ n K X i j = 0)
    (hKB : ∀ i j, i < n → j < n → matCommQ n K B i j = 0) :
    ∀ k : Nat,
      (∀ i j, i < n → j < n → matCommQ n K (iterAdQ n X k B) i j = 0)
      ∧ (∀ i j, i < n → j < n → iterAdQ n (matAddQ X K) k B i j = iterAdQ n X k B i j) := by
  intro k
  induction k with
  | zero => exact ⟨hKB, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨hKm, hEqm⟩ := ih
    constructor
    · intro i j hi hj
      exact matCommQ_jacobi_zero n K X (iterAdQ n X m B) hKX hKm i j hi hj
    · intro i j hi hj
      simp only [iterAdQ]
      rw [matCommQ_congr_right n (matAddQ X K) (iterAdQ n (matAddQ X K) m B) (iterAdQ n X m B) hEqm i j hi hj]
      rw [matCommQ_add_left n X K (iterAdQ n X m B) i j]
      have h0 := hKm i j hi hj
      grind

/-- Rational shift-algebra representation on Q x Bool for Theorem 1(2).
    qSumOp represents q_N = x + K_N; qCoordOp represents q = x;
    XOp is the undressed flip X; BposOp = U_+ X U_+^dag; BnegOp = U_- X U_-^dag. -/
def qSumOp (k0 k1 : Rat) (f : Rat → Bool → Rat) : Rat → Bool → Rat :=
  fun x b => (x + if b then k1 else k0) * f x b

def qCoordOp (f : Rat → Bool → Rat) : Rat → Bool → Rat :=
  fun x b => x * f x b

def XOp (f : Rat → Bool → Rat) : Rat → Bool → Rat :=
  fun x b => f x (!b)

def BposOp (k0 k1 : Rat) (f : Rat → Bool → Rat) : Rat → Bool → Rat :=
  fun x b => if b then f (x + (k1 - k0)) false else f (x + (k0 - k1)) true

def BnegOp (k0 k1 : Rat) (f : Rat → Bool → Rat) : Rat → Bool → Rat :=
  fun x b => if b then f (x + (k0 - k1)) false else f (x + (k1 - k0)) true

/-- Commutator [A, B] applied to f on Q x Bool. -/
def shiftComm (A B : (Rat → Bool → Rat) → (Rat → Bool → Rat))
    (f : Rat → Bool → Rat) (x : Rat) (b : Bool) : Rat :=
  A (B f) x b - B (A f) x b

/-- Theorem 2 (Complete Apples-to-Apples 6-Entry Dressing Sign Table, Theorem 1(2) in prose):
    Evaluates the commutators of all three operators {B_+, X, B_-} against BOTH
    generators q_N = x + K and q = x on Q x Bool for arbitrary rational k0, k1:
      Against q_N = x + K:
        [q_N, B_+] = 0,
        [q_N, X]   = (k_b - k_{!b}) * X,
        [q_N, B_-] = 2 * (k_b - k_{!b}) * B_-;
      Against q = x:
        [q, B_+]   = -(k_b - k_{!b}) * B_+,
        [q, X]     = 0,
        [q, B_-]   = +(k_b - k_{!b}) * B_-. -/
theorem thm02_dressing_sign_table
    (k0 k1 : Rat) (f : Rat → Bool → Rat) (x : Rat) (b : Bool) :
    let dK : Rat := if b then k1 - k0 else k0 - k1
    (shiftComm (qSumOp k0 k1) (BposOp k0 k1) f x b = 0)
    ∧ (shiftComm (qSumOp k0 k1) XOp f x b = dK * XOp f x b)
    ∧ (shiftComm (qSumOp k0 k1) (BnegOp k0 k1) f x b = 2 * dK * BnegOp k0 k1 f x b)
    ∧ (shiftComm qCoordOp (BposOp k0 k1) f x b = -dK * BposOp k0 k1 f x b)
    ∧ (shiftComm qCoordOp XOp f x b = 0)
    ∧ (shiftComm qCoordOp (BnegOp k0 k1) f x b = dK * BnegOp k0 k1 f x b) := by
  cases b <;>
    simp only [shiftComm, qSumOp, qCoordOp, XOp, BposOp, BnegOp, Bool.not_false, Bool.not_true] <;>
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Exact transition frequency m * delta + sum_j s_j * (p_j * dBase) for arbitrary N modes. -/
def rationalFreqSum (dBase : Rat) : List (Int × Int) → Rat
  | [] => 0
  | (s, p) :: rest => (s : Rat) * ((p : Rat) * dBase) + rationalFreqSum dBase rest

def intFreqCoeff : List (Int × Int) → Int
  | [] => 0
  | (s, p) :: rest => s * p + intFreqCoeff rest

private theorem nat_sqrt2_descent :
    ∀ s a b : Nat, a + b ≤ s → a * a = 2 * (b * b) → a = 0 ∧ b = 0 := by
  intro s
  induction s with
  | zero => intro a b hle _; omega
  | succ k ih =>
    intro a b hle heq
    by_cases ha0 : a = 0
    · subst ha0
      cases b with
      | zero => exact ⟨rfl, rfl⟩
      | succ b' =>
        have hpos : (b' + 1) * (b' + 1) > 0 := Nat.mul_pos (by omega) (by omega)
        omega
    · have ha_even : a % 2 = 0 := by
        by_cases hmod : a % 2 = 0
        · exact hmod
        · have hd : a = 2 * (a / 2) + 1 := by omega
          have h1 : a * a = 2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2)) + 1 := by grind
          omega
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_eq_sq : b * b = 2 * (a' * a') := by
        have h1 : (2 * a') * (2 * a') = 4 * (a' * a') := by grind
        rw [ha_eq, h1] at heq
        omega
      have hres := ih b a' (by omega) hb_eq_sq
      omega

private theorem nat_phi_descent :
    ∀ s a b : Nat, a + b ≤ s → a * a = a * b + b * b → a = 0 ∧ b = 0 := by
  intro s
  induction s with
  | zero => intro a b hle _; omega
  | succ k ih =>
    intro a b hle heq
    by_cases hab : a = 0 ∧ b = 0
    · exact hab
    · have hpar : a % 2 = 0 ∧ b % 2 = 0 := by
        have da : a = 2 * (a / 2) + a % 2 := by omega
        have db : b = 2 * (b / 2) + b % 2 := by omega
        have hmod : (a % 2) * (a % 2) % 2 = ((a % 2) * (b % 2) + (b % 2) * (b % 2)) % 2 := by
          have h1 : a * a = 2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2) * (a % 2)) + (a % 2) * (a % 2) := by grind
          have h2 : a * b + b * b =
              2 * (2 * (a / 2) * (b / 2) + (a / 2) * (b % 2) + (b / 2) * (a % 2)
                   + 2 * (b / 2) * (b / 2) + 2 * (b / 2) * (b % 2))
              + ((a % 2) * (b % 2) + (b % 2) * (b % 2)) := by grind
          omega
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] at hmod <;> omega
      let a' := a / 2
      let b' := b / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_eq : b = 2 * b' := by omega
      have hred : a' * a' = a' * b' + b' * b' := by
        have h1 : (2 * a') * (2 * a') = 4 * (a' * a') := by grind
        have h2 : (2 * a') * (2 * b') + (2 * b') * (2 * b') = 4 * (a' * b' + b' * b') := by grind
        rw [ha_eq, hb_eq, h1, h2] at heq
        omega
      have hres := ih a' b' (by omega) hred
      omega

/-- Theorem 3 (Arbitrary-N Rational Commensurability & Irrationality of sqrt(2) and phi, Theorem 1(3)):
    (i)  For any finite list of commensurate modes omega_j = p_j * dBase and bare spacing
         delta = q * dBase, every transition frequency m * delta + sum_j s_j * omega_j
         is an exact integer multiple of dBase.
    (ii) Constructive irrationality: a^2 = 2 b^2 => a = b = 0, and a^2 - a b - b^2 = 0 => a = b = 0. -/
theorem thm03_commensurability_and_irrationality
    (dBase : Rat) (q m : Int) (modes : List (Int × Int)) (a b : Int) :
    ((m : Rat) * ((q : Rat) * dBase) + rationalFreqSum dBase modes
      = ((m * q + intFreqCoeff modes : Int) : Rat) * dBase)
    ∧ (a * a = 2 * (b * b) → a = 0 ∧ b = 0)
    ∧ (a * a - a * b - b * b = 0 → a = 0 ∧ b = 0) := by
  have hcomm : ∀ ms : List (Int × Int),
      rationalFreqSum dBase ms = ((intFreqCoeff ms : Int) : Rat) * dBase := by
    intro ms
    induction ms with
    | nil => simp [rationalFreqSum, intFreqCoeff]
    | cons hd tl ih =>
      rcases hd with ⟨s, p⟩
      simp only [rationalFreqSum, intFreqCoeff, ih]
      push_cast
      grind
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomm modes]; push_cast; grind
  · intro h
    have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
      have ha : ((a.natAbs : Int) * (a.natAbs : Int)) = a * a := Int.natAbs_mul_self
      have hb : ((b.natAbs : Int) * (b.natAbs : Int)) = b * b := Int.natAbs_mul_self
      omega
    have ⟨h1, h2⟩ := nat_sqrt2_descent (a.natAbs + b.natAbs) a.natAbs b.natAbs (by omega) hnat
    exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩
  · intro h
    by_cases hsign : (a ≥ 0 ∧ b ≥ 0) ∨ (a ≤ 0 ∧ b ≤ 0)
    · have hnat : a.natAbs * a.natAbs = a.natAbs * b.natAbs + b.natAbs * b.natAbs := by
        rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hae : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
          have hbe : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb
          have h3 : (a.natAbs : Int) * (a.natAbs : Int)
              = (a.natAbs : Int) * (b.natAbs : Int) + (b.natAbs : Int) * (b.natAbs : Int) := by
            rw [hae, hbe]; omega
          exact Int.ofNat.inj h3
        · have hae : (a.natAbs : Int) = -a := Int.ofNat_natAbs_of_nonpos ha
          have hbe : (b.natAbs : Int) = -b := Int.ofNat_natAbs_of_nonpos hb
          have h3 : (a.natAbs : Int) * (a.natAbs : Int)
              = (a.natAbs : Int) * (b.natAbs : Int) + (b.natAbs : Int) * (b.natAbs : Int) := by
            rw [hae, hbe]; grind
          exact Int.ofNat.inj h3
      have ⟨h1, h2⟩ := nat_phi_descent (a.natAbs + b.natAbs) a.natAbs b.natAbs (by omega) hnat
      exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩
    · have hnat : b.natAbs * b.natAbs = b.natAbs * a.natAbs + a.natAbs * a.natAbs := by
        by_cases ha : a ≥ 0
        · have hb : b ≤ 0 := by omega
          have hae : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
          have hbe : (b.natAbs : Int) = -b := Int.ofNat_natAbs_of_nonpos hb
          have h3 : (b.natAbs : Int) * (b.natAbs : Int)
              = (b.natAbs : Int) * (a.natAbs : Int) + (a.natAbs : Int) * (a.natAbs : Int) := by
            rw [hae, hbe]; grind
          exact Int.ofNat.inj h3
        · have ha2 : a ≤ 0 := by omega
          have hb : b ≥ 0 := by omega
          have hae : (a.natAbs : Int) = -a := Int.ofNat_natAbs_of_nonpos ha2
          have hbe : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb
          have h3 : (b.natAbs : Int) * (b.natAbs : Int)
              = (b.natAbs : Int) * (a.natAbs : Int) + (a.natAbs : Int) * (a.natAbs : Int) := by
            rw [hae, hbe]; grind
          exact Int.ofNat.inj h3
      have ⟨h1, h2⟩ := nat_phi_descent (b.natAbs + a.natAbs) b.natAbs a.natAbs (by omega) hnat
      exact ⟨Int.natAbs_eq_zero.mp h2, Int.natAbs_eq_zero.mp h1⟩

/-- Exact 2x2 matrices over Q[i] for single-qubit KMS trace pairings and center dissolution. -/
def M2Q := Fin 2 → Fin 2 → CRat

def m2MulQ (A B : M2Q) : M2Q :=
  fun i j =>
    CRat.add (CRat.mul (A i ⟨0, by omega⟩) (B ⟨0, by omega⟩ j))
             (CRat.mul (A i ⟨1, by omega⟩) (B ⟨1, by omega⟩ j))

def m2TrQ (A : M2Q) : CRat :=
  CRat.add (A ⟨0, by omega⟩ ⟨0, by omega⟩) (A ⟨1, by omega⟩ ⟨1, by omega⟩)

def m2DiagQ (u0 u1 : CRat) : M2Q := fun i j =>
  match i.val, j.val with
  | 0, 0 => u0
  | 1, 1 => u1
  | _, _ => CRat.zero

/-- Single-qubit Weyl factor W_+(c, s) = c * I + i s * X, its adjoint W_-(c, s),
    and rotated factor alpha_eta(W_pm) = c * I +- i s (gam * X - nu * Y). -/
def weylRotQ (c s gam nu : Rat) : M2Q := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨c, 0⟩
  | 1, 1 => ⟨c, 0⟩
  | 0, 1 => ⟨-(s * nu), s * gam⟩
  | 1, 0 => ⟨s * nu, s * gam⟩
  | _, _ => CRat.zero

def weylAdjQ (c s : Rat) : M2Q := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨c, 0⟩
  | 1, 1 => ⟨c, 0⟩
  | 0, 1 => ⟨0, -s⟩
  | 1, 0 => ⟨0, -s⟩
  | _, _ => CRat.zero

/-- Single-qubit sine factor S_1(s) = s * X and rotated alpha_eta(S_1) = s (gam * X - nu * Y). -/
def sineOpQ (s : Rat) : M2Q := fun i j =>
  match i.val, j.val with
  | 0, 1 => ⟨s, 0⟩
  | 1, 0 => ⟨s, 0⟩
  | _, _ => CRat.zero

def sineRotQ (s gam nu : Rat) : M2Q := fun i j =>
  match i.val, j.val with
  | 0, 1 => ⟨s * gam, s * nu⟩
  | 1, 0 => ⟨s * gam, -(s * nu)⟩
  | _, _ => CRat.zero

/-- Theorem 4 (Exact 2x2 KMS Trace Pairings & r_pm Contraction Algebra, Thm 1(3)):
    (i)   Single-qubit 2x2 matrix KMS trace pairings with rho^{1/2} = diag(d0, d1)
          (where d0^2 + d1^2 = 1 and u = 2 d0 d1 = sech(lambda)):
            Tr(D W_+^dag D alpha_eta(W_+)) = c^2 + s^2 * u * gam  (Y-term cancels identically),
            Tr(D W_+^dag D alpha_eta(W_-)) = c^2 - s^2 * u * gam,
            Tr(D S_1^dag D alpha_eta(S_1)) = s^2 * u * gam.
    (ii)  Strict branch contractions for c^2 > 0, s^2 > 0, u > 0, -1 <= gam <= 1:
            r_+ = (c^2 + s^2 u gam)/(c^2 + s^2 u) satisfies -1 < r_+ < 1 whenever gam < 1,
            r_- = (c^2 - s^2 u gam)/(c^2 + s^2 u) satisfies -1 < r_- < 1 whenever gam > -1.
    (iii) Necessity of theta not in pi/2 + pi*Z: at c = 0, gam = -1 (with s != 0, u > 0),
          r_+ = -1 so |r_+| = 1 (contraction fails). -/
theorem thm04_exact_sine_correlator_factorization
    (d0 d1 c s gam nu : Rat) (hnorm : d0 * d0 + d1 * d1 = 1) :
    let D := m2DiagQ (CRat.ofRat d0) (CRat.ofRat d1)
    let u := 2 * d0 * d1
    (m2TrQ (m2MulQ (m2MulQ (m2MulQ D (weylAdjQ c s)) D) (weylRotQ c s gam nu))
      = CRat.ofRat (c * c + s * s * u * gam))
    ∧ (m2TrQ (m2MulQ (m2MulQ (m2MulQ D (weylAdjQ c s)) D) (weylRotQ c (-s) gam nu))
      = CRat.ofRat (c * c - s * s * u * gam))
    ∧ (m2TrQ (m2MulQ (m2MulQ (m2MulQ D (sineOpQ s)) D) (sineRotQ s gam nu))
      = CRat.ofRat (s * s * u * gam))
    ∧ (∀ c2 s2 uq gq : Rat, 0 < c2 → 0 < s2 → 0 < uq → -1 ≤ gq → gq < 1 →
        -(c2 + s2 * uq) < c2 + s2 * uq * gq ∧ c2 + s2 * uq * gq < c2 + s2 * uq)
    ∧ (∀ c2 s2 uq gq : Rat, 0 < c2 → 0 < s2 → 0 < uq → -1 < gq → gq ≤ 1 →
        -(c2 + s2 * uq) < c2 - s2 * uq * gq ∧ c2 - s2 * uq * gq < c2 + s2 * uq)
    ∧ (∀ s2 uq : Rat, 0 < s2 → 0 < uq → (0 + s2 * uq * (-1)) / (0 + s2 * uq) = -1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m2TrQ, m2MulQ, m2DiagQ, weylAdjQ, weylRotQ, CRat.ofRat, CRat.add, CRat.mul, CRat.zero]
    constructor
    · have h1 : d0 * c * d0 * c + d1 * c * d1 * c = (d0 * d0 + d1 * d1) * (c * c) := by grind
      rw [hnorm] at h1; grind
    · grind
  · simp [m2TrQ, m2MulQ, m2DiagQ, weylAdjQ, weylRotQ, CRat.ofRat, CRat.add, CRat.mul, CRat.zero]
    constructor
    · have h1 : d0 * c * d0 * c + d1 * c * d1 * c = (d0 * d0 + d1 * d1) * (c * c) := by grind
      rw [hnorm] at h1; grind
    · grind
  · simp [m2TrQ, m2MulQ, m2DiagQ, sineOpQ, sineRotQ, CRat.ofRat, CRat.add, CRat.mul, CRat.zero]
    constructor <;> grind
  · intro c2 s2 uq gq hc2 hs2 huq hlo hhi
    have hsu : 0 < s2 * uq := Rat.mul_pos hs2 huq
    have h1 : s2 * uq * gq < s2 * uq * 1 := by
      have hdiff : 0 < 1 - gq := by grind
      have hmul : 0 < (s2 * uq) * (1 - gq) := Rat.mul_pos hsu hdiff
      grind
    have h2 : s2 * uq * (-1) ≤ s2 * uq * gq := by
      have hdiff : 0 ≤ gq - (-1) := by grind
      have hmul : 0 ≤ (s2 * uq) * (gq - (-1)) := Rat.mul_nonneg (Rat.le_of_lt hsu) hdiff
      grind
    constructor <;> grind
  · intro c2 s2 uq gq hc2 hs2 huq hlo hhi
    have hsu : 0 < s2 * uq := Rat.mul_pos hs2 huq
    have h1 : s2 * uq * (-1) < s2 * uq * gq := by
      have hdiff : 0 < gq - (-1) := by grind
      have hmul : 0 < (s2 * uq) * (gq - (-1)) := Rat.mul_pos hsu hdiff
      grind
    have h2 : s2 * uq * gq ≤ s2 * uq * 1 := by
      have hdiff : 0 ≤ 1 - gq := by grind
      have hmul : 0 ≤ (s2 * uq) * (1 - gq) := Rat.mul_nonneg (Rat.le_of_lt hsu) hdiff
      grind
    constructor <;> grind
  · intro s2 uq hs2 huq
    have hne : s2 * uq ≠ 0 := Rat.ne_of_gt (Rat.mul_pos hs2 huq)
    have h1 : (0 + s2 * uq * (-1)) = -(s2 * uq) := by grind
    have h2 : (0 + s2 * uq) = s2 * uq := by grind
    rw [h1, h2]
    rw [Rat.div_def, Rat.neg_mul, Rat.mul_inv_cancel _ hne]

/-- Exact sum of a list of rationals. -/
def sumRatList : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRatList xs

private theorem sumRatList_ge_len_mul (lams : List Rat) (lamMin : Rat)
    (h : ∀ x ∈ lams, lamMin ≤ x) :
    (lams.length : Rat) * lamMin ≤ sumRatList lams := by
  induction lams with
  | nil => simp [sumRatList]
  | cons a rest ih =>
    have ha : lamMin ≤ a := h a (by simp)
    have hrest : (rest.length : Rat) * lamMin ≤ sumRatList rest :=
      ih (fun x hx => h x (by simp [hx]))
    simp only [sumRatList, List.length]
    push_cast
    grind

private theorem rat_archimedean (eps B : Rat) (heps : 0 < eps) :
    ∃ N : Nat, B < (N : Rat) * eps := by
  have hnum_pos : 0 < eps.num := rat_num_pos_of_pos heps
  have hden_pos : 0 < eps.den := eps.den_pos
  have heps_eq : (eps.den : Rat) * eps = (eps.num : Rat) := by
    have hdef : eps = (eps.num : Rat) / (eps.den : Rat) := rat_eq_num_div_den eps
    have hdne : (eps.den : Rat) ≠ 0 := by
      intro hz
      have hdn : eps.den = 0 := by exact_mod_cast hz
      omega
    calc
      (eps.den : Rat) * eps = (eps.den : Rat) * ((eps.num : Rat) / (eps.den : Rat)) := by
        exact congrArg ((eps.den : Rat) * ·) hdef
      _ = (eps.num : Rat) * ((eps.den : Rat) * (eps.den : Rat)⁻¹) := by rw [Rat.div_def]; grind
      _ = (eps.num : Rat) * 1 := by rw [Rat.mul_inv_cancel _ hdne]
      _ = (eps.num : Rat) := by grind
  have hge1 : (1 : Rat) ≤ (eps.den : Rat) * eps := by
    rw [heps_eq]
    have h1 : (1 : Int) ≤ eps.num := by omega
    exact_mod_cast h1
  let K : Nat := B.num.natAbs + 1
  have hB_lt_K : B < (K : Rat) := by
    have hBdef : B = (B.num : Rat) / (B.den : Rat) := rat_eq_num_div_den B
    have hBden : (1 : Rat) ≤ (B.den : Rat) := by
      have hd1 : 1 ≤ B.den := B.den_pos
      exact_mod_cast hd1
    have hBnum_le : (B.num : Rat) ≤ (B.num.natAbs : Rat) := by
      have hi : B.num ≤ (B.num.natAbs : Int) := Int.le_natAbs
      exact_mod_cast hi
    have hK_pos : (0 : Rat) < (K : Rat) := by
      have hk1 : 0 < K := by omega
      exact_mod_cast hk1
    have hBnum_lt_K : (B.num : Rat) < (K : Rat) := by
      have hKdef : (K : Rat) = (B.num.natAbs : Rat) + 1 := by
        simp only [K]; push_cast; rfl
      grind
    have hmul : (K : Rat) * (1 : Rat) ≤ (K : Rat) * (B.den : Rat) := by
      have hdiff : 0 ≤ (B.den : Rat) - 1 := by grind
      have hp := Rat.mul_nonneg (Rat.le_of_lt hK_pos) hdiff
      grind
    have hnum_lt_Kd : (B.num : Rat) < (K : Rat) * (B.den : Rat) := by grind
    have hBd_pos : (0 : Rat) < (B.den : Rat) := by
      have hd1 : 0 < B.den := B.den_pos
      exact_mod_cast hd1
    have hinv_pos : (0 : Rat) < (B.den : Rat)⁻¹ := Rat.inv_pos.mpr hBd_pos
    have hmul2 : (B.num : Rat) * (B.den : Rat)⁻¹ < ((K : Rat) * (B.den : Rat)) * (B.den : Rat)⁻¹ := by
      have hdiff : 0 < (K : Rat) * (B.den : Rat) - (B.num : Rat) := by grind
      have hp := Rat.mul_pos hdiff hinv_pos
      grind
    have hdne : (B.den : Rat) ≠ 0 := Rat.ne_of_gt hBd_pos
    have hsimp : ((K : Rat) * (B.den : Rat)) * (B.den : Rat)⁻¹ = (K : Rat) := by
      calc
        ((K : Rat) * (B.den : Rat)) * (B.den : Rat)⁻¹
            = (K : Rat) * ((B.den : Rat) * (B.den : Rat)⁻¹) := by grind
        _ = (K : Rat) * 1 := by rw [Rat.mul_inv_cancel _ hdne]
        _ = (K : Rat) := by grind
    rw [hBdef, Rat.div_def]
    rw [hsimp] at hmul2
    exact hmul2
  refine ⟨K * eps.den, ?_⟩
  have hK_nonneg : (0 : Rat) ≤ (K : Rat) := by
    have hk0 : 0 ≤ K := Nat.zero_le K
    exact_mod_cast hk0
  have hK_le : (K : Rat) ≤ (K : Rat) * ((eps.den : Rat) * eps) := by
    have hdiff : 0 ≤ (eps.den : Rat) * eps - 1 := by grind
    have hp := Rat.mul_nonneg hK_nonneg hdiff
    grind
  have hcast : ((K * eps.den : Nat) : Rat) * eps = (K : Rat) * ((eps.den : Rat) * eps) := by
    push_cast; grind
  rw [hcast]
  grind

/-- Theorem 5 (Exact Optimal Centering & Arbitrary-Positive-Rational Omega(N) Divergence, Thm 1(4)):
    For ANY positive rational lower bound lamMin > 0 (including 41/100, 85/100, etc.):
      (i)   Exact optimal centering: for any shift c0 and half-width S >= 0,
            every c : Q satisfies S <= max(absRat(c0 + S - c), absRat(c0 - S - c)),
            with exact equality at c = c0.
      (ii)  Linear lower bound: if every lam_j >= lamMin, then sum_j lam_j >= N * lamMin.
      (iii) Archimedean escape: for EVERY rational bound B : Q and positive factor alpha > 0,
            there exists N : Nat such that (N : Rat) * (lamMin * alpha) > B. -/
theorem thm05_modular_centered_seminorm_unbounded_rat
    (c0 S lamMin alpha B : Rat) (hS : 0 ≤ S) (hlam : 0 < lamMin) (halpha : 0 < alpha) :
    (∀ c : Rat, S ≤ max (absRat (c0 + S - c)) (absRat (c0 - S - c)))
    ∧ (max (absRat (c0 + S - c0)) (absRat (c0 - S - c0)) = S)
    ∧ (∀ lams : List Rat, (∀ x ∈ lams, lamMin ≤ x) → (lams.length : Rat) * lamMin ≤ sumRatList lams)
    ∧ (∃ N : Nat, B < (N : Rat) * (lamMin * alpha)) := by
  refine ⟨?_, ?_, fun lams hl => sumRatList_ge_len_mul lams lamMin hl, ?_⟩
  · intro c
    have h1 : c0 + S - c ≤ absRat (c0 + S - c) := by
      simp only [absRat]; grind
    have h2 : -(c0 - S - c) ≤ absRat (c0 - S - c) := by
      simp only [absRat]; grind
    simp only [max]
    grind
  · simp only [max, absRat]; grind
  · exact rat_archimedean (lamMin * alpha) B (Rat.mul_pos hlam halpha)

-- ============================================================================
-- SECTION 2: CONTINUUM su(1,1) ALGEBRA & NON-VACUOUS RATIONAL HYPERBOLICITY
-- ============================================================================

/-- Theorem 6 (su(1,1) Ladder Commutator & Rational Hyperbolic Double-Angle Identity, Prop. 1):
    (i)   Cleared Lanczos squares 4 (b_n^(k))^2 = n(n + 2k - 1) specialize to n(n+1) (k=1)
          and n(n+3) (k=2), and satisfy the su(1,1) ladder commutator
          n(n + 2k - 1) - (n + 1)(n + 2k) = -2(n + k) for all n, k : Q.
    (ii)  Non-vacuous rational hyperbolic parameterization: for EVERY nonzero t : Q
          (representing t = e^{eta/2}), c := (t^2 + 1)/(2t), s := (t^2 - 1)/(2t),
          and c2 := (t^4 + 1)/(2 t^2) (representing cosh(eta)) satisfy
            c^2 - s^2 = 1   and   c2 - 1 = 2 * s^2  (i.e. cosh(eta) - 1 = 2 sinh^2(eta/2)),
          with nontrivial witness t = 2 => c = 5/4, s = 3/4 != 0. -/
theorem thm06_su11_commutator_and_rational_hyperbolic (n k t : Rat) (ht : t ≠ 0) :
    let c := (t * t + 1) / (2 * t)
    let s := (t * t - 1) / (2 * t)
    let c2 := (t * t * t * t + 1) / (2 * (t * t))
    (n * (n + 2 * 1 - 1) = n * (n + 1)
     ∧ n * (n + 2 * 2 - 1) = n * (n + 3)
     ∧ n * (n + 2 * k - 1) - (n + 1) * (n + 2 * k) = -(2 * (n + k)))
    ∧ (c * c - s * s = 1 ∧ c2 - 1 = 2 * (s * s))
    ∧ (((2 : Rat) * 2 - 1) / (2 * 2) = 3 / 4 ∧ ((3 : Rat) / 4 ≠ 0)) := by
  dsimp only
  have h2t : (2 * t) ≠ 0 := by grind
  have h4t : (2 * t) * (2 * t) ≠ 0 := rat_mul_ne_zero h2t h2t
  have h2t2 : (2 * (t * t)) ≠ 0 := rat_mul_ne_zero (by grind) (rat_mul_ne_zero ht ht)
  have hcs : ((t * t + 1) / (2 * t)) * ((t * t + 1) / (2 * t))
      - ((t * t - 1) / (2 * t)) * ((t * t - 1) / (2 * t)) = 1 := by
    have hnum : (t * t + 1) * (t * t + 1) - (t * t - 1) * (t * t - 1) = (2 * t) * (2 * t) := by grind
    calc
      ((t * t + 1) / (2 * t)) * ((t * t + 1) / (2 * t))
          - ((t * t - 1) / (2 * t)) * ((t * t - 1) / (2 * t))
          = ((t * t + 1) * (t * t + 1) - (t * t - 1) * (t * t - 1)) * ((2 * t)⁻¹ * (2 * t)⁻¹) := by
            simp only [Rat.div_def]; grind
      _ = ((2 * t) * (2 * t)) * ((2 * t) * (2 * t))⁻¹ := by
            rw [hnum, ← rat_mul_inv (2 * t) (2 * t) h2t h2t]
      _ = 1 := Rat.mul_inv_cancel _ h4t
  have hdbl : (t * t * t * t + 1) / (2 * (t * t)) - 1
      = 2 * (((t * t - 1) / (2 * t)) * ((t * t - 1) / (2 * t))) := by
    have hnum1 : (t * t * t * t + 1) - 2 * (t * t) = (t * t - 1) * (t * t - 1) := by grind
    have hden : (2 * t) * (2 * t) = 2 * (2 * (t * t)) := by grind
    have hinv2 : (2 : Rat) * ((2 * t) * (2 * t))⁻¹ = (2 * (t * t))⁻¹ := by
      rw [hden, rat_mul_inv 2 (2 * (t * t)) (by grind) h2t2]
      have hc : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by grind)
      calc
        (2 : Rat) * ((2 * (t * t))⁻¹ * (2 : Rat)⁻¹)
            = ((2 : Rat) * (2 : Rat)⁻¹) * (2 * (t * t))⁻¹ := by grind
        _ = 1 * (2 * (t * t))⁻¹ := by rw [hc]
        _ = (2 * (t * t))⁻¹ := by grind
    calc
      (t * t * t * t + 1) / (2 * (t * t)) - 1
          = (t * t * t * t + 1) * (2 * (t * t))⁻¹ - (2 * (t * t)) * (2 * (t * t))⁻¹ := by
            rw [Rat.div_def, Rat.mul_inv_cancel _ h2t2]
      _ = ((t * t * t * t + 1) - 2 * (t * t)) * (2 * (t * t))⁻¹ := by grind
      _ = ((t * t - 1) * (t * t - 1)) * (2 * ((2 * t) * (2 * t))⁻¹) := by rw [hnum1, ← hinv2]
      _ = 2 * (((t * t - 1) * (t * t - 1)) * ((2 * t)⁻¹ * (2 * t)⁻¹)) := by
            rw [rat_mul_inv (2 * t) (2 * t) h2t h2t]; grind
      _ = 2 * (((t * t - 1) / (2 * t)) * ((t * t - 1) / (2 * t))) := by
            simp only [Rat.div_def]; grind
  refine ⟨⟨by grind, by grind, by grind⟩, ⟨hcs, hdbl⟩, ⟨by grind, by grind⟩⟩

-- ============================================================================
-- SECTION 3: CHIRALITY BLINDNESS, RANK-2 ESCAPE, JACOBI FLIP & VOLTERRA-DYSON
-- ============================================================================

private theorem iterAdC_trans (n : Nat) (H B : Nat → Nat → CRat) :
    ∀ k i j, i < n → j < n →
      iterAdC n (matTransC H) k (matTransC B) i j
      = if k % 2 = 0 then matTransC (iterAdC n H k B) i j
        else CRat.neg (matTransC (iterAdC n H k B) i j) := by
  intro k
  induction k with
  | zero => intro i j _ _; simp [iterAdC]
  | succ m ih =>
    intro i j hi hj
    simp only [iterAdC]
    have hcomm_eq : matCommC n (matTransC H) (iterAdC n (matTransC H) m (matTransC B)) i j
        = if m % 2 = 0
          then matCommC n (matTransC H) (matTransC (iterAdC n H m B)) i j
          else matCommC n (matTransC H) (matNegC (matTransC (iterAdC n H m B))) i j := by
      split
      · rename_i hm
        simp only [matCommC, matSubC]
        have hL := matMulC_congr n (matTransC H) (matTransC H)
          (iterAdC n (matTransC H) m (matTransC B)) (matTransC (iterAdC n H m B))
          (fun _ _ _ _ => rfl) (fun r c hr hc => by rw [ih r c hr hc]; simp [hm]) i j hi hj
        have hR := matMulC_congr n
          (iterAdC n (matTransC H) m (matTransC B)) (matTransC (iterAdC n H m B))
          (matTransC H) (matTransC H)
          (fun r c hr hc => by rw [ih r c hr hc]; simp [hm]) (fun _ _ _ _ => rfl) i j hi hj
        rw [hL, hR]
      · rename_i hm
        simp only [matCommC, matSubC]
        have hL := matMulC_congr n (matTransC H) (matTransC H)
          (iterAdC n (matTransC H) m (matTransC B)) (matNegC (matTransC (iterAdC n H m B)))
          (fun _ _ _ _ => rfl) (fun r c hr hc => by rw [ih r c hr hc]; simp [hm, matNegC]) i j hi hj
        have hR := matMulC_congr n
          (iterAdC n (matTransC H) m (matTransC B)) (matNegC (matTransC (iterAdC n H m B)))
          (matTransC H) (matTransC H)
          (fun r c hr hc => by rw [ih r c hr hc]; simp [hm, matNegC]) (fun _ _ _ _ => rfl) i j hi hj
        rw [hL, hR]
    rw [hcomm_eq]
    have hflip : matCommC n (matTransC H) (matTransC (iterAdC n H m B)) i j
        = CRat.neg (matTransC (matCommC n H (iterAdC n H m B)) i j) := by
      rw [matCommC_trans, matCommC_neg_swap]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1, hflip]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1, matCommC_neg_right, hflip, crat_neg_neg]

private theorem matTrC_ad_ibp (n : Nat) (H D A C : Nat → Nat → CRat)
    (hDH : ∀ i j, i < n → j < n → matMulC n D H i j = matMulC n H D i j) :
    matTrC n (matMulC n (matMulC n (matMulC n D A) D) (matCommC n H C))
    = CRat.neg (matTrC n (matMulC n (matMulC n (matMulC n D (matCommC n H A)) D) C)) := by
  -- Use cyclicity of trace and [D, H] = 0:
  -- Tr(D A D (H C - C H)) = Tr(D A D H C) - Tr(D A D C H) = Tr(D A H D C) - Tr(H D A D C)
  --                       = Tr(D (A H - H A) D C) = -Tr(D [H, A] D C).
  have hL : matTrC n (matMulC n (matMulC n (matMulC n D A) D) (matCommC n H C))
      = CRat.sub
          (matTrC n (matMulC n (matMulC n (matMulC n D A) D) (matMulC n H C)))
          (matTrC n (matMulC n (matMulC n (matMulC n D A) D) (matMulC n C H))) := by
    rw [← matTrC_sub]
    simp only [matTrC]
    apply sumCRat_congr; intro i _
    simp only [matSubC, matMulC, matCommC]
    rw [← sumCRat_sub]
    apply sumCRat_congr; intro k _
    exact crat_mul_sub _ _ _
  have hR : matTrC n (matMulC n (matMulC n (matMulC n D (matCommC n H A)) D) C)
      = CRat.sub
          (matTrC n (matMulC n (matMulC n (matMulC n D (matMulC n H A)) D) C))
          (matTrC n (matMulC n (matMulC n (matMulC n D (matMulC n A H)) D) C)) := by
    rw [← matTrC_sub]
    simp only [matTrC]
    apply sumCRat_congr; intro i _
    simp only [matSubC, matMulC, matCommC]
    have hstep1 : ∀ l, sumCRat n (fun r => CRat.mul (D i r) (CRat.sub (sumCRat n (fun p => CRat.mul (H r p) (A p l))) (sumCRat n (fun p => CRat.mul (A r p) (H p l)))))
        = CRat.sub (sumCRat n (fun r => CRat.mul (D i r) (sumCRat n (fun p => CRat.mul (H r p) (A p l)))))
                   (sumCRat n (fun r => CRat.mul (D i r) (sumCRat n (fun p => CRat.mul (A r p) (H p l))))) := by
      intro l; rw [← sumCRat_sub]; apply sumCRat_congr; intro r _; exact crat_mul_sub _ _ _
    have hstep2 : ∀ m, sumCRat n (fun l => CRat.mul (sumCRat n (fun r => CRat.mul (D i r) (CRat.sub (sumCRat n (fun p => CRat.mul (H r p) (A p l))) (sumCRat n (fun p => CRat.mul (A r p) (H p l)))))) (D l m))
        = CRat.sub (sumCRat n (fun l => CRat.mul (sumCRat n (fun r => CRat.mul (D i r) (sumCRat n (fun p => CRat.mul (H r p) (A p l))))) (D l m)))
                   (sumCRat n (fun l => CRat.mul (sumCRat n (fun r => CRat.mul (D i r) (sumCRat n (fun p => CRat.mul (A r p) (H p l))))) (D l m))) := by
      intro m; rw [← sumCRat_sub]; apply sumCRat_congr; intro l _; rw [hstep1 l, crat_sub_mul]
    rw [← sumCRat_sub]; apply sumCRat_congr; intro m _; rw [hstep2 m, crat_sub_mul]
  -- Now prove Term1_L = Term2_R and Term2_L = Term1_R!
  have hT1 : matTrC n (matMulC n (matMulC n (matMulC n D A) D) (matMulC n H C))
      = matTrC n (matMulC n (matMulC n (matMulC n D (matMulC n A H)) D) C) := by
    have h1 : ∀ i, i < n →
        matMulC n (matMulC n (matMulC n D A) D) (matMulC n H C) i i
        = matMulC n (matMulC n (matMulC n D (matMulC n A H)) D) C i i := by
      intro i hi
      calc
        matMulC n (matMulC n (matMulC n D A) D) (matMulC n H C) i i
            = matMulC n (matMulC n (matMulC n (matMulC n D A) D) H) C i i := by rw [← matMulC_assoc]
        _ = matMulC n (matMulC n (matMulC n D A) (matMulC n D H)) C i i := by
            apply matMulC_congr n _ _ C C (fun r c _ _ => matMulC_assoc n (matMulC n D A) D H r c) (fun _ _ _ _ => rfl) i i hi hi
        _ = matMulC n (matMulC n (matMulC n D A) (matMulC n H D)) C i i := by
            apply matMulC_congr n _ _ C C
              (fun r c hr hc => matMulC_congr n (matMulC n D A) (matMulC n D A) (matMulC n D H) (matMulC n H D)
                (fun _ _ _ _ => rfl) hDH r c hr hc)
              (fun _ _ _ _ => rfl) i i hi hi
        _ = matMulC n (matMulC n (matMulC n (matMulC n D A) H) D) C i i := by
            apply matMulC_congr n _ _ C C (fun r c _ _ => (matMulC_assoc n (matMulC n D A) H D r c).symm) (fun _ _ _ _ => rfl) i i hi hi
        _ = matMulC n (matMulC n (matMulC n D (matMulC n A H)) D) C i i := by
            apply matMulC_congr n _ _ C C
              (fun r c hr hc => matMulC_congr n (matMulC n (matMulC n D A) H) (matMulC n D (matMulC n A H)) D D
                (fun a b _ _ => matMulC_assoc n D A H a b) (fun _ _ _ _ => rfl) r c hr hc)
              (fun _ _ _ _ => rfl) i i hi hi
    simp only [matTrC]; apply sumCRat_congr; exact h1
  have hT2 : matTrC n (matMulC n (matMulC n (matMulC n D A) D) (matMulC n C H))
      = matTrC n (matMulC n (matMulC n (matMulC n D (matMulC n H A)) D) C) := by
    have hstepA : matTrC n (matMulC n (matMulC n (matMulC n D A) D) (matMulC n C H))
        = matTrC n (matMulC n (matMulC n (matMulC n (matMulC n D A) D) C) H) := by
      simp only [matTrC]; apply sumCRat_congr; intro i _; exact (matMulC_assoc n _ C H i i).symm
    rw [hstepA, matTrC_mul_comm]
    simp only [matTrC]
    apply sumCRat_congr; intro i hi
    calc
      matMulC n H (matMulC n (matMulC n (matMulC n D A) D) C) i i
          = matMulC n (matMulC n H (matMulC n (matMulC n D A) D)) C i i := by rw [← matMulC_assoc]
      _ = matMulC n (matMulC n (matMulC n H (matMulC n D A)) D) C i i := by
          apply matMulC_congr n _ _ C C (fun r c _ _ => (matMulC_assoc n H (matMulC n D A) D r c).symm) (fun _ _ _ _ => rfl) i i hi hi
      _ = matMulC n (matMulC n (matMulC n (matMulC n H D) A) D) C i i := by
          apply matMulC_congr n _ _ C C
            (fun r c hr hc => matMulC_congr n (matMulC n H (matMulC n D A)) (matMulC n (matMulC n H D) A) D D
              (fun a b _ _ => (matMulC_assoc n H D A a b).symm) (fun _ _ _ _ => rfl) r c hr hc)
            (fun _ _ _ _ => rfl) i i hi hi
      _ = matMulC n (matMulC n (matMulC n (matMulC n D H) A) D) C i i := by
          apply matMulC_congr n _ _ C C
            (fun r c hr hc => matMulC_congr n (matMulC n (matMulC n H D) A) (matMulC n (matMulC n D H) A) D D
              (fun a b ha hb => matMulC_congr n (matMulC n H D) (matMulC n D H) A A
                (fun p q hp hq => (hDH p q hp hq).symm) (fun _ _ _ _ => rfl) a b ha hb)
              (fun _ _ _ _ => rfl) r c hr hc)
            (fun _ _ _ _ => rfl) i i hi hi
      _ = matMulC n (matMulC n (matMulC n D (matMulC n H A)) D) C i i := by
          apply matMulC_congr n _ _ C C
            (fun r c hr hc => matMulC_congr n (matMulC n (matMulC n D H) A) (matMulC n D (matMulC n H A)) D D
              (fun a b _ _ => matMulC_assoc n D H A a b) (fun _ _ _ _ => rfl) r c hr hc)
            (fun _ _ _ _ => rfl) i i hi hi
  rw [hL, hR, hT1, hT2, crat_neg_sub]

private theorem matTrC_iterAd_ibp (n : Nat) (H D A C : Nat → Nat → CRat)
    (hDH : ∀ i j, i < n → j < n → matMulC n D H i j = matMulC n H D i j) :
    ∀ k : Nat,
      matTrC n (matMulC n (matMulC n (matMulC n D A) D) (iterAdC n H k C))
      = if k % 2 = 0
        then matTrC n (matMulC n (matMulC n (matMulC n D (iterAdC n H k A)) D) C)
        else CRat.neg (matTrC n (matMulC n (matMulC n (matMulC n D (iterAdC n H k A)) D) C)) := by
  intro k
  induction k generalizing A with
  | zero => simp [iterAdC]
  | succ m ih =>
    have hstep := matTrC_ad_ibp n H D A (iterAdC n H m C) hDH
    simp only [iterAdC]
    rw [hstep]
    have hrec := ih (matCommC n H A)
    have hcomm_iter : ∀ r i j, i < n → j < n →
        iterAdC n H r (matCommC n H A) i j = iterAdC n H (r + 1) A i j := by
      intro r
      induction r with
      | zero => intro i j _ _; rfl
      | succ p ihp =>
        intro i j hi hj
        change CRat.sub (matMulC n H (iterAdC n H p (matCommC n H A)) i j)
                        (matMulC n (iterAdC n H p (matCommC n H A)) H i j)
             = CRat.sub (matMulC n H (iterAdC n H (p + 1) A) i j)
                        (matMulC n (iterAdC n H (p + 1) A) H i j)
        have h1 := matMulC_congr n H H (iterAdC n H p (matCommC n H A)) (iterAdC n H (p + 1) A)
          (fun _ _ _ _ => rfl) ihp i j hi hj
        have h2 := matMulC_congr n (iterAdC n H p (matCommC n H A)) (iterAdC n H (p + 1) A) H H
          ihp (fun _ _ _ _ => rfl) i j hi hj
        rw [h1, h2]
    have htr_eq : matTrC n (matMulC n (matMulC n (matMulC n D (iterAdC n H m (matCommC n H A))) D) C)
        = matTrC n (matMulC n (matMulC n (matMulC n D (iterAdC n H (m + 1) A)) D) C) := by
      simp only [matTrC]
      apply sumCRat_congr; intro i hi
      apply matMulC_congr n _ _ C C
        (fun r c hr hc => matMulC_congr n _ _ D D
          (fun a b ha hb => matMulC_congr n D D _ _ (fun _ _ _ _ => rfl) (hcomm_iter m) a b ha hb)
          (fun _ _ _ _ => rfl) r c hr hc)
        (fun _ _ _ _ => rfl) i i hi hi
    rw [hrec, htr_eq]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]; rfl
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte, crat_neg_neg]; rfl

private theorem matTrC_kms_trans_general (n : Nat) (H D A B : Nat → Nat → CRat)
    (hA : ∀ i j, i < n → j < n → matTransC A i j = A i j)
    (hB : ∀ i j, i < n → j < n → matTransC B i j = B i j) (k : Nat) :
    matTrC n (matMulC n (matMulC n (matMulC n (matTransC D) A) (matTransC D)) (iterAdC n (matTransC H) k B))
    = if k % 2 = 0
      then matTrC n (matMulC n (matMulC n (matMulC n D A) D) (iterAdC n H k B))
      else CRat.neg (matTrC n (matMulC n (matMulC n (matMulC n D A) D) (iterAdC n H k B))) := by
  have hX : ∀ i j, i < n → j < n →
      matMulC n (matMulC n (matTransC D) A) (matTransC D) i j
      = matTransC (matMulC n (matMulC n D A) D) i j := by
    intro i j hi hj
    rw [matMulC_trans, matMulC_assoc]
    apply matMulC_congr n (matTransC D) (matTransC D) _ _
      (fun _ _ _ _ => rfl)
      (fun r c hr hc => by
        rw [matMulC_trans]
        exact matMulC_congr n A (matTransC A) (matTransC D) (matTransC D)
          (fun p q hp hq => (hA p q hp hq).symm) (fun _ _ _ _ => rfl) r c hr hc)
      i j hi hj
  have hY : ∀ i j, i < n → j < n →
      iterAdC n (matTransC H) k B i j
      = if k % 2 = 0 then matTransC (iterAdC n H k B) i j
        else CRat.neg (matTransC (iterAdC n H k B) i j) := by
    intro i j hi hj
    have hB_eq : iterAdC n (matTransC H) k B i j = iterAdC n (matTransC H) k (matTransC B) i j := by
      clear hX
      induction k generalizing i j with
      | zero => exact (hB i j hi hj).symm
      | succ m ihm =>
        simp only [iterAdC, matCommC, matSubC]
        have h1 := matMulC_congr n (matTransC H) (matTransC H) (iterAdC n (matTransC H) m B)
          (iterAdC n (matTransC H) m (matTransC B)) (fun _ _ _ _ => rfl) ihm i j hi hj
        have h2 := matMulC_congr n (iterAdC n (matTransC H) m B)
          (iterAdC n (matTransC H) m (matTransC B)) (matTransC H) (matTransC H)
          ihm (fun _ _ _ _ => rfl) i j hi hj
        rw [h1, h2]
    rw [hB_eq]
    exact iterAdC_trans n H B k i j hi hj
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
    have htr1 : matTrC n (matMulC n (matMulC n (matMulC n (matTransC D) A) (matTransC D)) (iterAdC n (matTransC H) k B))
        = matTrC n (matMulC n (matTransC (matMulC n (matMulC n D A) D)) (matTransC (iterAdC n H k B))) := by
      simp only [matTrC]; apply sumCRat_congr; intro i hi
      exact matMulC_congr n _ _ _ _ hX (fun r c hr hc => by rw [hY r c hr hc]; simp [hk]) i i hi hi
    rw [htr1]
    have htr2 : matTrC n (matMulC n (matTransC (matMulC n (matMulC n D A) D)) (matTransC (iterAdC n H k B)))
        = matTrC n (matTransC (matMulC n (iterAdC n H k B) (matMulC n (matMulC n D A) D))) := by
      simp only [matTrC]; apply sumCRat_congr; intro i _
      exact (matMulC_trans n (iterAdC n H k B) (matMulC n (matMulC n D A) D) i i).symm
    rw [htr2, matTrC_trans, matTrC_mul_comm]
  · simp only [hk, ↓reduceIte]
    have htr1 : matTrC n (matMulC n (matMulC n (matMulC n (matTransC D) A) (matTransC D)) (iterAdC n (matTransC H) k B))
        = matTrC n (matMulC n (matTransC (matMulC n (matMulC n D A) D)) (matNegC (matTransC (iterAdC n H k B)))) := by
      simp only [matTrC]; apply sumCRat_congr; intro i hi
      exact matMulC_congr n _ _ _ _ hX (fun r c hr hc => by rw [hY r c hr hc]; simp [hk, matNegC]) i i hi hi
    rw [htr1]
    have htr_neg : matTrC n (matMulC n (matTransC (matMulC n (matMulC n D A) D)) (matNegC (matTransC (iterAdC n H k B))))
        = CRat.neg (matTrC n (matMulC n (matTransC (matMulC n (matMulC n D A) D)) (matTransC (iterAdC n H k B)))) := by
      rw [← matTrC_neg]
      simp only [matTrC, matNegC, matMulC]
      apply sumCRat_congr; intro i _
      rw [← sumCRat_neg]
      apply sumCRat_congr; intro r _
      exact crat_mul_neg _ _
    rw [htr_neg]
    have htr2 : matTrC n (matMulC n (matTransC (matMulC n (matMulC n D A) D)) (matTransC (iterAdC n H k B)))
        = matTrC n (matTransC (matMulC n (iterAdC n H k B) (matMulC n (matMulC n D A) D))) := by
      simp only [matTrC]; apply sumCRat_congr; intro i _
      exact (matMulC_trans n (iterAdC n H k B) (matMulC n (matMulC n D A) D) i i).symm
    rw [htr2, matTrC_trans, matTrC_mul_comm]

/-- Theorem 7 (General-n Single-Port & All-Orders KMS Real-Shear Chirality Blindness + Counterexample, Thm 2(1)):
    (i)   General-n single-port transposition invariance: ((H^T)^k)_{ij} = (H^k)_{ji},
          hence for any real vector v : Nat -> Q, v^T (H^T)^k v = v^T H^k v for all k >= 0.
    (ii)  General-n all-orders finite-temperature KMS real-shear blindness: for EVERY n >= 1,
          EVERY H : M_n(Q[i]), EVERY commuting weight matrix D ([D, H] = 0, modeling rho^{1/2}),
          and EVERY symmetric shear B = B^T:
            * all odd KMS moments Tr(D B D ad_H^{2m+1}(B)) = 0, and
            * ALL KMS moments Tr(D^T B D^T ad_{H^T}^k(B)) = Tr(D B D ad_H^k(B)) are strictly
              invariant under H -> H^T, D -> D^T for every k >= 0!
    (iii) Necessity of real |0> in Part 1: on 2x2 H = sigma_y (H^T = -H) with complex state
          |v> = (1, i)^T, <v | H | v> = 2 != -2 = <v | H^T | v>. -/
theorem thm07_general_n_single_port_and_real_shear_blindness
    (n : Nat) (H D B : Nat → Nat → CRat) (v : Nat → Rat)
    (hDH : ∀ i j, i < n → j < n → matMulC n D H i j = matMulC n H D i j)
    (hB : ∀ i j, i < n → j < n → matTransC B i j = B i j) :
    (∀ k i j, i < n → j < n → matPowC n (matTransC H) k i j = matPowC n H k j i)
    ∧ (∀ k, sumCRat n (fun i => sumCRat n (fun j => CRat.mul (CRat.ofRat (v i)) (CRat.mul (matPowC n (matTransC H) k i j) (CRat.ofRat (v j)))))
          = sumCRat n (fun i => sumCRat n (fun j => CRat.mul (CRat.ofRat (v i)) (CRat.mul (matPowC n H k i j) (CRat.ofRat (v j))))))
    ∧ (∀ m, matTrC n (matMulC n (matMulC n (matMulC n D B) D) (iterAdC n H (2 * m + 1) B)) = CRat.zero)
    ∧ (∀ k, matTrC n (matMulC n (matMulC n (matMulC n (matTransC D) B) (matTransC D)) (iterAdC n (matTransC H) k B))
          = matTrC n (matMulC n (matMulC n (matMulC n D B) D) (iterAdC n H k B)))
    ∧ (let sy : M2Q := fun i j => match i.val, j.val with | 0, 1 => ⟨0, -1⟩ | 1, 0 => ⟨0, 1⟩ | _, _ => CRat.zero
       let syT : M2Q := fun i j => sy j i
       let w : Fin 2 → CRat := fun i => if i.val = 0 then ⟨1, 0⟩ else ⟨0, 1⟩
       let expVal (M : M2Q) : CRat :=
         CRat.add
           (CRat.add (CRat.mul (CRat.conj (w ⟨0, by omega⟩)) (CRat.mul (M ⟨0, by omega⟩ ⟨0, by omega⟩) (w ⟨0, by omega⟩)))
                     (CRat.mul (CRat.conj (w ⟨0, by omega⟩)) (CRat.mul (M ⟨0, by omega⟩ ⟨1, by omega⟩) (w ⟨1, by omega⟩))))
           (CRat.add (CRat.mul (CRat.conj (w ⟨1, by omega⟩)) (CRat.mul (M ⟨1, by omega⟩ ⟨0, by omega⟩) (w ⟨0, by omega⟩)))
                     (CRat.mul (CRat.conj (w ⟨1, by omega⟩)) (CRat.mul (M ⟨1, by omega⟩ ⟨1, by omega⟩) (w ⟨1, by omega⟩))))
       expVal sy = ⟨2, 0⟩ ∧ expVal syT = ⟨-2, 0⟩ ∧ expVal sy ≠ expVal syT) := by
  have hpow : ∀ k i j, i < n → j < n → matPowC n (matTransC H) k i j = matPowC n H k j i := by
    intro k
    induction k with
    | zero =>
      intro i j _ _
      simp only [matPowC, matIdC]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    | succ m ih =>
      intro i j hi hj
      rw [matPowC_succ_right n H m j i hj hi]
      simp only [matPowC, matMulC, matTransC]
      apply sumCRat_congr; intro l hl
      rw [ih l j hl hj, crat_mul_comm]
  have hodd : ∀ m, matTrC n (matMulC n (matMulC n (matMulC n D B) D) (iterAdC n H (2 * m + 1) B)) = CRat.zero := by
    intro m
    have hibp := matTrC_iterAd_ibp n H D B B hDH (2 * m + 1)
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte] at hibp
    have htr : matTrC n (matMulC n (matMulC n (matMulC n D (iterAdC n H (2 * m + 1) B)) D) B)
        = matTrC n (matMulC n (matMulC n (matMulC n D B) D) (iterAdC n H (2 * m + 1) B)) := by
      -- Cyclicity: Tr(D X D B) = Tr((D X) (D B)) = Tr((D B) (D X)) = Tr(D B D X)
      calc
        matTrC n (matMulC n (matMulC n (matMulC n D (iterAdC n H (2 * m + 1) B)) D) B)
            = matTrC n (matMulC n (matMulC n D (iterAdC n H (2 * m + 1) B)) (matMulC n D B)) := by
              simp only [matTrC]; apply sumCRat_congr; intro i _; exact matMulC_assoc n _ D B i i
        _ = matTrC n (matMulC n (matMulC n D B) (matMulC n D (iterAdC n H (2 * m + 1) B))) := matTrC_mul_comm n _ _
        _ = matTrC n (matMulC n (matMulC n (matMulC n D B) D) (iterAdC n H (2 * m + 1) B)) := by
              simp only [matTrC]; apply sumCRat_congr; intro i _; exact (matMulC_assoc n _ D _ i i).symm
    rw [htr] at hibp
    cases hval : matTrC n (matMulC n (matMulC n (matMulC n D B) D) (iterAdC n H (2 * m + 1) B)) with
    | mk re im =>
      rw [hval] at hibp
      simp only [CRat.neg, CRat.mk.injEq] at hibp
      simp only [CRat.zero, CRat.mk.injEq]
      constructor <;> grind
  refine ⟨hpow, ?_, hodd, ?_, ?_⟩
  · intro k
    have h1 : sumCRat n (fun i => sumCRat n (fun j => CRat.mul (CRat.ofRat (v i)) (CRat.mul (matPowC n (matTransC H) k i j) (CRat.ofRat (v j)))))
        = sumCRat n (fun i => sumCRat n (fun j => CRat.mul (CRat.ofRat (v j)) (CRat.mul (matPowC n H k j i) (CRat.ofRat (v i))))) := by
      apply sumCRat_congr; intro i hi
      apply sumCRat_congr; intro j hj
      rw [hpow k i j hi hj]
      rw [crat_mul_comm (CRat.ofRat (v i)), ← crat_mul_assoc, crat_mul_comm (matPowC n H k j i), crat_mul_assoc]
    rw [h1, sumCRat_swap]
  · intro k
    have htr := matTrC_kms_trans_general n H D B B hB hB k
    rw [htr]
    by_cases hk : k % 2 = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hk_odd : k = 2 * (k / 2) + 1 := by omega
      rw [hk_odd, hodd (k / 2), crat_neg_zero]
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simp [CRat.add, CRat.mul, CRat.conj, CRat.zero]; constructor <;> grind
    · simp [CRat.add, CRat.mul, CRat.conj, CRat.zero]; constructor <;> grind
    · intro h
      simp only [CRat.add, CRat.mul, CRat.conj, CRat.zero, CRat.mk.injEq] at h
      grind

/-- 3x3 chiral Kerr/Peierls horizon Hamiltonian H(d0, d1, d2, c, s) over Q[i]. -/
def M3Q := Fin 3 → Fin 3 → CRat

def m3MulQ (A B : M3Q) : M3Q :=
  fun i j =>
    CRat.add
      (CRat.add (CRat.mul (A i ⟨0, by omega⟩) (B ⟨0, by omega⟩ j))
                (CRat.mul (A i ⟨1, by omega⟩) (B ⟨1, by omega⟩ j)))
      (CRat.mul (A i ⟨2, by omega⟩) (B ⟨2, by omega⟩ j))

def m3CommQ (A B : M3Q) : M3Q := fun i j => CRat.sub (m3MulQ A B i j) (m3MulQ B A i j)

def m3TrQ (A : M3Q) : CRat :=
  CRat.add (CRat.add (A ⟨0, by omega⟩ ⟨0, by omega⟩) (A ⟨1, by omega⟩ ⟨1, by omega⟩))
           (A ⟨2, by omega⟩ ⟨2, by omega⟩)

def kerrH3Q (d0 d1 d2 c s : Rat) : M3Q := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨d0, 0⟩
  | 1, 1 => ⟨d1, 0⟩
  | 2, 2 => ⟨d2, 0⟩
  | 0, 1 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩
  | 1, 2 => ⟨1, 0⟩
  | 2, 1 => ⟨1, 0⟩
  | 0, 2 => ⟨c, -s⟩
  | 2, 0 => ⟨c, s⟩
  | _, _ => CRat.zero

def hPlus3Q : M3Q := fun i j =>
  match i.val, j.val with | 0, 1 => CRat.one | 1, 0 => CRat.one | _, _ => CRat.zero

def hCross3Q : M3Q := fun i j =>
  match i.val, j.val with | 1, 2 => CRat.one | 2, 1 => CRat.one | _, _ => CRat.zero

/-- General tridiagonal Jacobi matrix T(a, b) and diagonal sign reflection S = diag((-1)^i). -/
def jacobiMat (a b : Nat → Rat) (i j : Nat) : Rat :=
  if i = j then a i
  else if j = i + 1 then b i
  else if i = j + 1 then b j
  else 0

def signDiag (i : Nat) : Rat := if i % 2 = 0 then 1 else -1

/-- Theorem 8 (General-n Rank-2 Helicity Escape, Odd-Moment Flip & Jacobi Reflection, Thm 2(2)-(3)):
    (i)   For ANY n >= 1, Hermitian H, commuting Hermitian D ([D, H] = 0), and symmetric
          shears hp, hx, the complex helicity seed B_+ = hp + i hx (unnormalized by sqrt(2)) obeys:
            * under H -> H^T, D -> D^T, every kth KMS moment of B_+ transforms by (-1)^k
              (even moments invariant, odd moments flip sign);
            * Tr(D B_+^dag D [H, B_+]) = 2 i * Tr(D hp D [H, hx]) = ⟨-2 Im Tr(D hp D [H, hx]), 0⟩.
    (ii)  Constructive 3x3 Peierls witness: Tr(h_+ [H(+s), h_x]) = ⟨0, -2s⟩ flips to ⟨0, +2s⟩
          under s -> -s, strictly nonzero for all s != 0.
    (iii) Exact Jacobi reflection: for arbitrary diagonal drift a(i) and positive couplings b(i),
          (-S T(a, b) S)_{ij} = T(-a, +b)_{ij} (flips every a_n -> -a_n, keeps every b_n invariant). -/
theorem thm08_rank2_helicity_escape_and_jacobi_flip
    (n : Nat) (H D hp hx : Nat → Nat → CRat)
    (hDH : ∀ i j, i < n → j < n → matMulC n D H i j = matMulC n H D i j)
    (hHdag : ∀ i j, i < n → j < n → matDagC H i j = H i j)
    (hDdag : ∀ i j, i < n → j < n → matDagC D i j = D i j)
    (hhp : ∀ i j, i < n → j < n → matTransC hp i j = hp i j)
    (hhx : ∀ i j, i < n → j < n → matTransC hx i j = hx i j)
    (hhpdag : ∀ i j, i < n → j < n → matDagC hp i j = hp i j)
    (hhxdag : ∀ i j, i < n → j < n → matDagC hx i j = hx i j)
    (d0 d1 d2 c s : Rat) (a b : Nat → Rat) :
    let Bp : Nat → Nat → CRat := fun i j => CRat.add (hp i j) (CRat.mul CRat.I (hx i j))
    let Bpdag : Nat → Nat → CRat := fun i j => CRat.sub (hp i j) (CRat.mul CRat.I (hx i j))
    (∀ k, matTrC n (matMulC n (matMulC n (matMulC n (matTransC D) Bpdag) (matTransC D)) (iterAdC n (matTransC H) k Bp))
        = if k % 2 = 0
          then matTrC n (matMulC n (matMulC n (matMulC n D Bpdag) D) (iterAdC n H k Bp))
          else CRat.neg (matTrC n (matMulC n (matMulC n (matMulC n D Bpdag) D) (iterAdC n H k Bp))))
    ∧ (matTrC n (matMulC n (matMulC n (matMulC n D Bpdag) D) (matCommC n H Bp))
        = CRat.ofRat (-(2 * (matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx))).im)))
    ∧ (m3TrQ (m3MulQ hPlus3Q (m3CommQ (kerrH3Q d0 d1 d2 c s) hCross3Q)) = ⟨0, -(2 * s)⟩
       ∧ m3TrQ (m3MulQ hPlus3Q (m3CommQ (kerrH3Q d0 d1 d2 c (-s)) hCross3Q)) = ⟨0, 2 * s⟩
       ∧ (s ≠ 0 → m3TrQ (m3MulQ hPlus3Q (m3CommQ (kerrH3Q d0 d1 d2 c s) hCross3Q))
                ≠ m3TrQ (m3MulQ hPlus3Q (m3CommQ (kerrH3Q d0 d1 d2 c (-s)) hCross3Q))))
    ∧ (∀ i j : Nat, -(signDiag i * jacobiMat a b i j * signDiag j) = jacobiMat (fun r => -a r) b i j) := by
  dsimp only
  have hBp_sym : ∀ i j, i < n → j < n →
      matTransC (fun r c => CRat.add (hp r c) (CRat.mul CRat.I (hx r c))) i j
      = CRat.add (hp i j) (CRat.mul CRat.I (hx i j)) := by
    intro i j hi hj
    have h1 := hhp i j hi hj
    have h2 := hhx i j hi hj
    simp only [matTransC] at h1 h2 ⊢
    rw [h1, h2]
  have hBpdag_sym : ∀ i j, i < n → j < n →
      matTransC (fun r c => CRat.sub (hp r c) (CRat.mul CRat.I (hx r c))) i j
      = CRat.sub (hp i j) (CRat.mul CRat.I (hx i j)) := by
    intro i j hi hj
    have h1 := hhp i j hi hj
    have h2 := hhx i j hi hj
    simp only [matTransC] at h1 h2 ⊢
    rw [h1, h2]
  refine ⟨fun k => matTrC_kms_trans_general n H D _ _ hBpdag_sym hBp_sym k, ?_, ?_, ?_⟩
  · -- Expand Tr(D (hp - i hx) D [H, hp + i hx]) using odd-moment vanishing of hp, hx and IBP!
    have hpp0 : matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hp)) = CRat.zero :=
      (thm07_general_n_single_port_and_real_shear_blindness n H D hp (fun _ => 0) hDH hhp).2.2.1 0
    have hxx0 : matTrC n (matMulC n (matMulC n (matMulC n D hx) D) (matCommC n H hx)) = CRat.zero :=
      (thm07_general_n_single_port_and_real_shear_blindness n H D hx (fun _ => 0) hDH hhx).2.2.1 0
    -- Cross term: Tr(D hx D [H, hp]) = -Tr(D [H, hx] D hp) = -Tr(D hp D [H, hx])
    have hxp : matTrC n (matMulC n (matMulC n (matMulC n D hx) D) (matCommC n H hp))
        = CRat.neg (matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx))) := by
      have hibp := matTrC_ad_ibp n H D hx hp hDH
      rw [hibp]
      congr 1
      calc
        matTrC n (matMulC n (matMulC n (matMulC n D (matCommC n H hx)) D) hp)
            = matTrC n (matMulC n (matMulC n D (matCommC n H hx)) (matMulC n D hp)) := by
              simp only [matTrC]; apply sumCRat_congr; intro i _; exact matMulC_assoc n _ D hp i i
        _ = matTrC n (matMulC n (matMulC n D hp) (matMulC n D (matCommC n H hx))) := matTrC_mul_comm n _ _
        _ = matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx)) := by
              simp only [matTrC]; apply sumCRat_congr; intro i _; exact (matMulC_assoc n _ D _ i i).symm
    -- Purely imaginary check: conj(Tr(D hp D [H, hx])) = Tr((D hp D [H, hx])^dag) = -Tr(D hp D [H, hx])
    have hpure : CRat.conj (matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx)))
        = CRat.neg (matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx))) := by
      rw [← matTrC_dag]
      have hdag_comm : ∀ i j, i < n → j < n →
          matDagC (matCommC n H hx) i j = CRat.neg (matCommC n H hx i j) := by
        intro i j hi hj
        simp only [matDagC, matCommC, matSubC, crat_conj_sub]
        have h1 : CRat.conj (matMulC n H hx j i) = matMulC n hx H i j := by
          have hd := matMulC_dag n H hx i j
          simp only [matDagC] at hd
          rw [hd]
          exact matMulC_congr n (matDagC hx) hx (matDagC H) H hhxdag hHdag i j hi hj
        have h2 : CRat.conj (matMulC n hx H j i) = matMulC n H hx i j := by
          have hd := matMulC_dag n hx H i j
          simp only [matDagC] at hd
          rw [hd]
          exact matMulC_congr n (matDagC H) H (matDagC hx) hx hHdag hhxdag i j hi hj
        rw [h1, h2, crat_neg_sub]
      have hdag_DhpD' : ∀ i j, i < n → j < n →
          matDagC (matMulC n (matMulC n D hp) D) i j = matMulC n (matMulC n D hp) D i j := by
        intro i j hi hj
        rw [matMulC_dag]
        have h1 : matMulC n (matDagC D) (matDagC (matMulC n D hp)) i j
            = matMulC n D (matMulC n hp D) i j := by
          apply matMulC_congr n (matDagC D) D _ _ hDdag
            (fun r c hr hc => by
              rw [matMulC_dag]
              exact matMulC_congr n (matDagC hp) hp (matDagC D) D hhpdag hDdag r c hr hc)
            i j hi hj
        rw [h1, ← matMulC_assoc]
      have htr_dag : matTrC n (matDagC (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx)))
          = matTrC n (matMulC n (matNegC (matCommC n H hx)) (matMulC n (matMulC n D hp) D)) := by
        simp only [matTrC]; apply sumCRat_congr; intro i hi
        rw [matMulC_dag]
        exact matMulC_congr n _ _ _ _ hdag_comm hdag_DhpD' i i hi hi
      rw [htr_dag]
      have hneg_out : matTrC n (matMulC n (matNegC (matCommC n H hx)) (matMulC n (matMulC n D hp) D))
          = CRat.neg (matTrC n (matMulC n (matCommC n H hx) (matMulC n (matMulC n D hp) D))) := by
        rw [← matTrC_neg]
        simp only [matTrC, matNegC, matMulC]
        apply sumCRat_congr; intro i _
        rw [← sumCRat_neg]
        apply sumCRat_congr; intro k _
        exact crat_neg_mul _ _
      rw [hneg_out, matTrC_mul_comm]
    -- Now expand linearity of Tr(D (hp - i hx) D [H, hp + i hx]) directly!
    have hexpand :
        matTrC n (matMulC n (matMulC n (matMulC n D (fun r c => CRat.sub (hp r c) (CRat.mul CRat.I (hx r c)))) D)
          (matCommC n H (fun r c => CRat.add (hp r c) (CRat.mul CRat.I (hx r c)))))
        = CRat.add
            (CRat.add
              (matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hp)))
              (CRat.mul CRat.I (matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx)))))
            (CRat.add
              (CRat.neg (CRat.mul CRat.I (matTrC n (matMulC n (matMulC n (matMulC n D hx) D) (matCommC n H hp)))))
              (matTrC n (matMulC n (matMulC n (matMulC n D hx) D) (matCommC n H hx)))) := by
      -- Prove pointwise bilinear expansion of the matrix products
      have hcomm_lin : ∀ i j,
          matCommC n H (fun r c => CRat.add (hp r c) (CRat.mul CRat.I (hx r c))) i j
          = CRat.add (matCommC n H hp i j) (CRat.mul CRat.I (matCommC n H hx i j)) := by
        intro i j
        simp only [matCommC, matSubC, matMulC]
        have h1 : sumCRat n (fun k => CRat.mul (H i k) (CRat.add (hp k j) (CRat.mul CRat.I (hx k j))))
            = CRat.add (sumCRat n (fun k => CRat.mul (H i k) (hp k j)))
                       (CRat.mul CRat.I (sumCRat n (fun k => CRat.mul (H i k) (hx k j)))) := by
          rw [← sumCRat_mul_left, ← sumCRat_add]
          apply sumCRat_congr; intro k _
          rw [crat_mul_add, ← crat_mul_assoc, crat_mul_comm (H i k) CRat.I, crat_mul_assoc]
        have h2 : sumCRat n (fun k => CRat.mul (CRat.add (hp i k) (CRat.mul CRat.I (hx i k))) (H k j))
            = CRat.add (sumCRat n (fun k => CRat.mul (hp i k) (H k j)))
                       (CRat.mul CRat.I (sumCRat n (fun k => CRat.mul (hx i k) (H k j)))) := by
          rw [← sumCRat_mul_left, ← sumCRat_add]
          apply sumCRat_congr; intro k _
          rw [crat_add_mul, crat_mul_assoc]
        rw [h1, h2]
        cases sumCRat n (fun k => CRat.mul (H i k) (hp k j))
        cases sumCRat n (fun k => CRat.mul (H i k) (hx k j))
        cases sumCRat n (fun k => CRat.mul (hp i k) (H k j))
        cases sumCRat n (fun k => CRat.mul (hx i k) (H k j))
        simp [CRat.add, CRat.sub, CRat.mul, CRat.I]; constructor <;> grind
      have hleft_lin : ∀ i j,
          matMulC n (matMulC n D (fun r c => CRat.sub (hp r c) (CRat.mul CRat.I (hx r c)))) D i j
          = CRat.sub (matMulC n (matMulC n D hp) D i j)
                     (CRat.mul CRat.I (matMulC n (matMulC n D hx) D i j)) := by
        intro i j
        have hinner : ∀ k,
            matMulC n D (fun r c => CRat.sub (hp r c) (CRat.mul CRat.I (hx r c))) i k
            = CRat.sub (matMulC n D hp i k) (CRat.mul CRat.I (matMulC n D hx i k)) := by
          intro k
          simp only [matMulC]
          rw [← sumCRat_mul_left, ← sumCRat_sub]
          apply sumCRat_congr; intro r _
          rw [crat_mul_sub, ← crat_mul_assoc, crat_mul_comm (D i r) CRat.I, crat_mul_assoc]
        change sumCRat n (fun k => CRat.mul (matMulC n D (fun r c => CRat.sub (hp r c) (CRat.mul CRat.I (hx r c))) i k) (D k j))
             = CRat.sub (sumCRat n (fun k => CRat.mul (matMulC n D hp i k) (D k j)))
                        (CRat.mul CRat.I (sumCRat n (fun k => CRat.mul (matMulC n D hx i k) (D k j))))
        rw [← sumCRat_mul_left, ← sumCRat_sub]
        apply sumCRat_congr; intro k _
        rw [hinner k, crat_sub_mul, crat_mul_assoc]
      have htr_lin : ∀ P1 P2 Q1 Q2 : Nat → Nat → CRat,
          matTrC n (matMulC n (fun r c => CRat.sub (P1 r c) (CRat.mul CRat.I (P2 r c)))
                              (fun r c => CRat.add (Q1 r c) (CRat.mul CRat.I (Q2 r c))))
          = CRat.add
              (CRat.add (matTrC n (matMulC n P1 Q1)) (CRat.mul CRat.I (matTrC n (matMulC n P1 Q2))))
              (CRat.add (CRat.neg (CRat.mul CRat.I (matTrC n (matMulC n P2 Q1))))
                        (matTrC n (matMulC n P2 Q2))) := by
        intro P1 P2 Q1 Q2
        simp only [matTrC, matMulC]
        rw [← sumCRat_mul_left, ← sumCRat_mul_left, ← sumCRat_neg, ← sumCRat_add, ← sumCRat_add, ← sumCRat_add]
        apply sumCRat_congr; intro i _
        rw [← sumCRat_mul_left, ← sumCRat_mul_left, ← sumCRat_neg, ← sumCRat_add, ← sumCRat_add, ← sumCRat_add]
        apply sumCRat_congr; intro k _
        cases P1 i k; cases P2 i k; cases Q1 k i; cases Q2 k i
        simp [CRat.add, CRat.sub, CRat.neg, CRat.mul, CRat.I]; constructor <;> grind
      have hrew : matTrC n (matMulC n (matMulC n (matMulC n D (fun r c => CRat.sub (hp r c) (CRat.mul CRat.I (hx r c)))) D)
            (matCommC n H (fun r c => CRat.add (hp r c) (CRat.mul CRat.I (hx r c)))))
          = matTrC n (matMulC n (fun r c => CRat.sub (matMulC n (matMulC n D hp) D r c) (CRat.mul CRat.I (matMulC n (matMulC n D hx) D r c)))
                                (fun r c => CRat.add (matCommC n H hp r c) (CRat.mul CRat.I (matCommC n H hx r c)))) := by
        simp only [matTrC]; apply sumCRat_congr; intro i hi
        exact matMulC_congr n _ _ _ _ (fun r c _ _ => hleft_lin r c) (fun r c _ _ => hcomm_lin r c) i i hi hi
      rw [hrew]
      exact htr_lin _ _ _ _
    rw [hexpand, hpp0, hxx0, hxp]
    cases hval : matTrC n (matMulC n (matMulC n (matMulC n D hp) D) (matCommC n H hx)) with
    | mk re im =>
      rw [hval] at hpure
      simp only [CRat.conj, CRat.neg, CRat.mk.injEq] at hpure
      simp [CRat.add, CRat.neg, CRat.mul, CRat.I, CRat.zero, CRat.ofRat]
      constructor <;> grind
  · have h1 : m3TrQ (m3MulQ hPlus3Q (m3CommQ (kerrH3Q d0 d1 d2 c s) hCross3Q)) = ⟨0, -(2 * s)⟩ := by
      simp [m3TrQ, m3MulQ, m3CommQ, hPlus3Q, hCross3Q, kerrH3Q, CRat.add, CRat.sub, CRat.mul, CRat.one, CRat.zero]
      grind
    have h2 : m3TrQ (m3MulQ hPlus3Q (m3CommQ (kerrH3Q d0 d1 d2 c (-s)) hCross3Q)) = ⟨0, 2 * s⟩ := by
      simp [m3TrQ, m3MulQ, m3CommQ, hPlus3Q, hCross3Q, kerrH3Q, CRat.add, CRat.sub, CRat.mul, CRat.one, CRat.zero]
      grind
    refine ⟨h1, h2, ?_⟩
    intro hs hEq
    rw [h1, h2] at hEq
    have him : -(2 * s) = 2 * s := congrArg CRat.im hEq
    grind
  · intro i j
    simp only [jacobiMat, signDiag]
    by_cases h1 : i = j
    · subst h1
      by_cases hp : i % 2 = 0 <;> simp [hp] <;> grind
    · by_cases h2 : j = i + 1
      · subst h2
        by_cases hp : i % 2 = 0
        · have hp1 : (i + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1]; grind
        · have hp1 : (i + 1) % 2 = 0 := by omega
          simp [hp, hp1]; grind
      · by_cases h3 : i = j + 1
        · subst h3
          have hne2 : j ≠ j + 1 + 1 := by omega
          by_cases hp : j % 2 = 0
          · have hp1 : (j + 1) % 2 ≠ 0 := by omega
            simp [hne2, hp, hp1]; grind
          · have hp1 : (j + 1) % 2 = 0 := by omega
            simp [hne2, hp, hp1]; grind
        · simp [h1, h2, h3]

/-- Theorem 9 (General-n 4-Term Volterra-Dyson Resolvent Identity & Quadratic Bound, Thm 3):
    (i)   For ANY dimension n >= 1 and ANY matrices G0, G0t, GV, GVt, V in M_n(Q[i])
          satisfying the right/left algebraic Dyson equations
            GV  = G0  - GV  * V * G0,
            GVt = G0t - G0t * V * GVt,
          the exact 4-term Volterra-Dyson resolvent identity holds entrywise:
            GV - GVt = Delta0 - Delta0 * V * GVt - GV * V * Delta0 + GV * V * Delta0 * V * GVt,
          where Delta0 = G0 - G0t.
    (ii)  For all rational L >= 4, 1 + 2L + L^2/2 < 1 + L + L^2/2 + L^3/6 + L^4/24.
    (iii) For all Nat n >= 5, 1 + 2n + n^2/2 < 2^n (cleared: 2 + 4n + n^2 < 2 * 2^n). -/
theorem thm09_volterra_resolvent_and_kd_bound
    (n : Nat) (G0 G0t GV GVt V : Nat → Nat → CRat)
    (hGV  : ∀ i j, i < n → j < n → GV i j = matSubC G0 (matMulC n (matMulC n GV V) G0) i j)
    (hGVt : ∀ i j, i < n → j < n → GVt i j = matSubC G0t (matMulC n (matMulC n G0t V) GVt) i j) :
    let D0 := matSubC G0 G0t
    (∀ i j, i < n → j < n →
      matSubC GV GVt i j
      = matAddC
          (matSubC (matSubC D0 (matMulC n (matMulC n D0 V) GVt)) (matMulC n (matMulC n GV V) D0))
          (matMulC n (matMulC n (matMulC n (matMulC n GV V) D0) V) GVt) i j)
    ∧ (∀ L : Rat, 4 ≤ L →
        1 + 2 * L + L * L / 2 < 1 + L + L * L / 2 + L * L * L / 6 + L * L * L * L / 24)
    ∧ (∀ m : Nat, 5 ≤ m → 2 + 4 * m + m * m < 2 * (2 ^ m)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    -- Helper: matrix multiplication distributes over matSubC on both sides
    have hmul_sub_L : ∀ A B C : Nat → Nat → CRat, ∀ r c,
        matMulC n (matSubC A B) C r c = matSubC (matMulC n A C) (matMulC n B C) r c := by
      intro A B C r c
      simp only [matMulC, matSubC]
      rw [← sumCRat_sub]
      apply sumCRat_congr; intro k _; exact crat_sub_mul _ _ _
    have hmul_sub_R : ∀ A B C : Nat → Nat → CRat, ∀ r c,
        matMulC n A (matSubC B C) r c = matSubC (matMulC n A B) (matMulC n A C) r c := by
      intro A B C r c
      simp only [matMulC, matSubC]
      rw [← sumCRat_sub]
      apply sumCRat_congr; intro k _; exact crat_mul_sub _ _ _
    -- Step 1: expand each of the 3 product terms in terms of G0 and G0t
    have hP1 : matMulC n (matMulC n (matSubC G0 G0t) V) GVt i j
        = CRat.sub (matMulC n (matMulC n G0 V) GVt i j) (matMulC n (matMulC n G0t V) GVt i j) := by
      have h1 : matMulC n (matMulC n (matSubC G0 G0t) V) GVt i j
          = matMulC n (matSubC (matMulC n G0 V) (matMulC n G0t V)) GVt i j :=
        matMulC_congr n _ _ GVt GVt (fun r c _ _ => hmul_sub_L G0 G0t V r c) (fun _ _ _ _ => rfl) i j hi hj
      rw [h1, hmul_sub_L]; rfl
    have hP2 : matMulC n (matMulC n GV V) (matSubC G0 G0t) i j
        = CRat.sub (matMulC n (matMulC n GV V) G0 i j) (matMulC n (matMulC n GV V) G0t i j) :=
      hmul_sub_R (matMulC n GV V) G0 G0t i j
    have hP3 : matMulC n (matMulC n (matMulC n (matMulC n GV V) (matSubC G0 G0t)) V) GVt i j
        = CRat.sub
            (matMulC n (matMulC n (matMulC n (matMulC n GV V) G0) V) GVt i j)
            (matMulC n (matMulC n (matMulC n (matMulC n GV V) G0t) V) GVt i j) := by
      have h1 : matMulC n (matMulC n (matMulC n (matMulC n GV V) (matSubC G0 G0t)) V) GVt i j
          = matMulC n (matMulC n (matSubC (matMulC n (matMulC n GV V) G0) (matMulC n (matMulC n GV V) G0t)) V) GVt i j :=
        matMulC_congr n _ _ GVt GVt
          (fun r c hr hc => matMulC_congr n _ _ V V (fun a b _ _ => hmul_sub_R _ G0 G0t a b) (fun _ _ _ _ => rfl) r c hr hc)
          (fun _ _ _ _ => rfl) i j hi hj
      have h2 : matMulC n (matMulC n (matSubC (matMulC n (matMulC n GV V) G0) (matMulC n (matMulC n GV V) G0t)) V) GVt i j
          = matMulC n (matSubC (matMulC n (matMulC n (matMulC n GV V) G0) V) (matMulC n (matMulC n (matMulC n GV V) G0t) V)) GVt i j :=
        matMulC_congr n _ _ GVt GVt (fun r c _ _ => hmul_sub_L _ _ V r c) (fun _ _ _ _ => rfl) i j hi hj
      rw [h1, h2, hmul_sub_L]; rfl
    -- Step 2: use Dyson equations inside the 4-factor products!
    -- From hGV: (GV V G0) = G0 - GV, so (GV V G0) V GVt = G0 V GVt - GV V GVt!
    have hD1 : matMulC n (matMulC n (matMulC n (matMulC n GV V) G0) V) GVt i j
        = CRat.sub (matMulC n (matMulC n G0 V) GVt i j) (matMulC n (matMulC n GV V) GVt i j) := by
      have hsub : ∀ r c, r < n → c < n → matMulC n (matMulC n GV V) G0 r c = matSubC G0 GV r c := by
        intro r c hr hc
        have hg := hGV r c hr hc
        simp only [matSubC] at hg ⊢
        cases h1 : G0 r c; cases h2 : GV r c; cases h3 : matMulC n (matMulC n GV V) G0 r c
        rw [h1, h2, h3] at hg
        simp only [CRat.sub, CRat.mk.injEq] at hg ⊢
        constructor <;> grind
      have h1 : matMulC n (matMulC n (matMulC n (matMulC n GV V) G0) V) GVt i j
          = matMulC n (matMulC n (matSubC G0 GV) V) GVt i j :=
        matMulC_congr n _ _ GVt GVt
          (fun r c hr hc => matMulC_congr n _ _ V V hsub (fun _ _ _ _ => rfl) r c hr hc)
          (fun _ _ _ _ => rfl) i j hi hj
      have h2 : matMulC n (matMulC n (matSubC G0 GV) V) GVt i j
          = matMulC n (matSubC (matMulC n G0 V) (matMulC n GV V)) GVt i j :=
        matMulC_congr n _ _ GVt GVt (fun r c _ _ => hmul_sub_L G0 GV V r c) (fun _ _ _ _ => rfl) i j hi hj
      rw [h1, h2, hmul_sub_L]; rfl
    -- From hGVt: (G0t V GVt) = G0t - GVt, so (GV V) (G0t V GVt) = GV V G0t - GV V GVt!
    have hD2 : matMulC n (matMulC n (matMulC n (matMulC n GV V) G0t) V) GVt i j
        = CRat.sub (matMulC n (matMulC n GV V) G0t i j) (matMulC n (matMulC n GV V) GVt i j) := by
      have hsub : ∀ r c, r < n → c < n → matMulC n (matMulC n G0t V) GVt r c = matSubC G0t GVt r c := by
        intro r c hr hc
        have hg := hGVt r c hr hc
        simp only [matSubC] at hg ⊢
        cases h1 : G0t r c; cases h2 : GVt r c; cases h3 : matMulC n (matMulC n G0t V) GVt r c
        rw [h1, h2, h3] at hg
        simp only [CRat.sub, CRat.mk.injEq] at hg ⊢
        constructor <;> grind
      have hreassoc : matMulC n (matMulC n (matMulC n (matMulC n GV V) G0t) V) GVt i j
          = matMulC n (matMulC n GV V) (matMulC n (matMulC n G0t V) GVt) i j := by
        calc
          matMulC n (matMulC n (matMulC n (matMulC n GV V) G0t) V) GVt i j
              = matMulC n (matMulC n (matMulC n GV V) (matMulC n G0t V)) GVt i j := by
                apply matMulC_congr n _ _ GVt GVt (fun r c _ _ => matMulC_assoc n (matMulC n GV V) G0t V r c)
                  (fun _ _ _ _ => rfl) i j hi hj
          _ = matMulC n (matMulC n GV V) (matMulC n (matMulC n G0t V) GVt) i j := matMulC_assoc n _ _ GVt i j
      rw [hreassoc]
      have h1 : matMulC n (matMulC n GV V) (matMulC n (matMulC n G0t V) GVt) i j
          = matMulC n (matMulC n GV V) (matSubC G0t GVt) i j :=
        matMulC_congr n _ _ _ _ (fun _ _ _ _ => rfl) hsub i j hi hj
      rw [h1, hmul_sub_R]; rfl
    -- Step 3: combine all four terms — every intermediate product cancels identically!
    have hg1 := hGV i j hi hj
    have hg2 := hGVt i j hi hj
    simp only [matAddC, matSubC] at hg1 hg2 ⊢
    rw [hP1, hP2, hP3, hD1, hD2, hg1, hg2]
    cases G0 i j; cases G0t i j
    cases matMulC n (matMulC n GV V) G0 i j
    cases matMulC n (matMulC n G0t V) GVt i j
    cases matMulC n (matMulC n G0 V) GVt i j
    cases matMulC n (matMulC n GV V) G0t i j
    cases matMulC n (matMulC n GV V) GVt i j
    simp [CRat.add, CRat.sub]
    constructor <;> grind
  · intro L hL
    have hL2 : 16 ≤ L * L := by
      have h1 : 0 ≤ (L - 4) * (L + 4) := Rat.mul_nonneg (by grind) (by grind)
      grind
    have hL3 : 64 ≤ L * L * L := by
      have h1 : 0 ≤ (L * L - 16) * L := Rat.mul_nonneg (by grind) (by grind)
      have h2 : 64 ≤ 16 * L := by grind
      grind
    have hL4 : 256 ≤ L * L * L * L := by
      have h1 : 0 ≤ (L * L * L - 64) * L := Rat.mul_nonneg (by grind) (by grind)
      have h2 : 256 ≤ 64 * L := by grind
      grind
    have hcomb : 24 * L < 4 * (L * L * L) + (L * L * L * L) := by
      have h1 : 0 ≤ (L * L - 16) * (4 * L + L * L) := Rat.mul_nonneg (by grind) (by grind)
      -- Since L >= 4, 4*L^2 + L^3 >= 4*16 + 64 = 128 > 24, so L*(4*L^2 + L^3) >= 128*L > 24*L
      have h2 : 128 ≤ 4 * (L * L) + L * L * L := by grind
      have h3 : 0 ≤ (4 * (L * L) + L * L * L - 128) * L := Rat.mul_nonneg (by grind) (by grind)
      grind
    grind
  · intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 4
      · subst hk; decide
      · have hk5 : 5 ≤ k := by omega
        have hih := ih hk5
        have hpow : 2 ^ (k + 1) = 2 * (2 ^ k) := by rw [Nat.pow_succ]; omega
        have hk2 : 25 ≤ k * k := Nat.mul_le_mul hk5 hk5
        have hquad : 2 + 4 * (k + 1) + (k + 1) * (k + 1) ≤ 2 * (2 + 4 * k + k * k) := by
          have hid : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
          omega
        omega

-- ============================================================================
-- SECTION 4: DMV CUTOFF, FINITE DYADIC-GRID TRACE & CENTER DISSOLUTION
-- ============================================================================

/-- Theorem 10 (Sharp Iff O(theta^2) Fuzzy-Sphere Positivity Cutoff, Section III):
    For any positive rational theta^2 = p / q (p > 0, q > 0), the O(theta^2) weight
    P(l) = 1 - (p/q) * l * (l + 1):
      (i)   is strictly decreasing for all l : Nat,
      (ii)  satisfies the exact sharp threshold equivalence:
              P(l) <= 0  <->  q <= p * l * (l + 1)  (equivalently l(l+1) >= 1/theta^2),
      (iii) exact boundary witness at p = 1, q = 12 (theta^2 = 1/12): P(2) > 0 and P(3) = 0. -/
theorem thm10_dmv_positivity_cutoff_exact (p q : Rat) (hp : 0 < p) (hq : 0 < q) :
    let P (l : Nat) : Rat := 1 - (p / q) * ((l : Rat) * ((l : Rat) + 1))
    (∀ l : Nat, P (l + 1) < P l)
    ∧ (∀ l : Nat, P l ≤ 0 ↔ q ≤ p * ((l : Rat) * ((l : Rat) + 1)))
    ∧ (0 < (1 : Rat) - ((1 : Rat) / 12) * (2 * 3) ∧ (1 : Rat) - ((1 : Rat) / 12) * (3 * 4) = 0) := by
  dsimp only
  have hpq : 0 < p / q := rat_div_pos hp hq
  have hqinv : 0 < q⁻¹ := Rat.inv_pos.mpr hq
  have hqne : q ≠ 0 := Rat.ne_of_gt hq
  have hcancel : q * q⁻¹ = 1 := Rat.mul_inv_cancel q hqne
  refine ⟨?_, ?_, ⟨by grind, by grind⟩⟩
  · intro l
    have hstep : ((l + 1 : Nat) : Rat) * (((l + 1 : Nat) : Rat) + 1) - (l : Rat) * ((l : Rat) + 1)
        = 2 * (l : Rat) + 2 := by push_cast; grind
    have hpos : 0 < 2 * (l : Rat) + 2 := by
      have hl0 : (0 : Rat) ≤ (l : Rat) := by exact_mod_cast Nat.zero_le l
      grind
    have hmul : 0 < (p / q) * (2 * (l : Rat) + 2) := Rat.mul_pos hpq hpos
    grind
  · intro l
    constructor
    · intro hPl
      have h1 : 1 ≤ (p / q) * ((l : Rat) * ((l : Rat) + 1)) := by grind
      have hdiff : 0 ≤ (p / q) * ((l : Rat) * ((l : Rat) + 1)) - 1 := by grind
      have hm := Rat.mul_nonneg hdiff (Rat.le_of_lt hq)
      have hrew : ((p / q) * ((l : Rat) * ((l : Rat) + 1)) - 1) * q
          = p * ((l : Rat) * ((l : Rat) + 1)) * (q * q⁻¹) - q := by
        simp only [Rat.div_def]; grind
      rw [hrew, hcancel] at hm
      grind
    · intro hql
      have hdiff : 0 ≤ p * ((l : Rat) * ((l : Rat) + 1)) - q := by grind
      have hm := Rat.mul_nonneg hdiff (Rat.le_of_lt hqinv)
      simp only [Rat.div_def]
      grind

/-- Exact integer powers of a nonzero rational r (representing e^{h_{r+1}} > 0). -/
def ratPowNat (r : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => ratPowNat r k * r

private theorem ratPowNat_add (r : Rat) (a b : Nat) :
    ratPowNat r (a + b) = ratPowNat r a * ratPowNat r b := by
  induction b with
  | zero => simp [ratPowNat]
  | succ k ih =>
    rw [Nat.add_succ, ratPowNat, ratPowNat, ih]; grind

private theorem ratPowNat_two_mul (r : Rat) (k : Nat) :
    ratPowNat r (2 * k) = ratPowNat (r * r) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, ratPowNat, ratPowNat, ratPowNat, ih]; grind

/-- Theorem 11 (Multi-Point Finite Dyadic-Grid Trace Compatibility, Theorem 4(1)):
    On a finite coarse dyadic grid k in {0, ..., M-1} with half-cell ratio r = e^{h_{r+1}} != 0,
    piecewise-constant lift f_fine(2k) = f_fine(2k+1) = f(k), dyadic qubit shift s <= 2M
    (representing lambda = s * h_{r+1}), and interior-supported f_fine vanishing on the
    boundary bands j < s and j >= 2M - s:
      (i)   Half-cell splitting over ALL M coarse cells:
              (r - 1) * sum_{j=0}^{2M-1} r^j f_fine(j) = (r^2 - 1) * sum_{k=0}^{M-1} r^{2k} f(k).
      (ii)  Positive dyadic shift (+s):
              sum_{j=0}^{2M-1} r^j f_fine(j + s) = (r^s)^{-1} * sum_{j=0}^{2M-1} r^j f_fine(j).
      (iii) Negative dyadic shift (-s):
              sum_{j=0}^{2M-1} r^j f_fine^{neg}(j) = r^s * sum_{j=0}^{2M-1} r^j f_fine(j).
      (iv)  Exact 2-branch shifted trace compatibility combining (i)-(iii) with
            Z = r^s + (r^s)^{-1} != 0:
              ((r - 1) / Z) * (sum_{j=0}^{2M-1} r^j f_fine(j + s)
                             + sum_{j=0}^{2M-1} r^j f_fine^{neg}(j))
              = (r^2 - 1) * sum_{k=0}^{M-1} r^{2k} f(k). -/
theorem thm11_dyadic_grid_trace_compatibility
    (M s : Nat) (r : Rat) (hr : r ≠ 0) (hs : s ≤ 2 * M)
    (hZne : ratPowNat r s + (ratPowNat r s)⁻¹ ≠ 0)
    (f : Nat → Rat) :
    let fFine (j : Nat) : Rat := f (j / 2)
    let fFineNeg (j : Nat) : Rat := if j < s then 0 else f ((j - s) / 2)
    let Z : Rat := ratPowNat r s + (ratPowNat r s)⁻¹
    ((r - 1) * sumRat (2 * M) (fun j => ratPowNat r j * fFine j)
      = (r * r - 1) * sumRat M (fun k => ratPowNat (r * r) k * f k))
    ∧ ((∀ j, j < s → fFine j = 0) →
       (∀ j, 2 * M - s ≤ j → fFine j = 0) →
       (sumRat (2 * M) (fun j => ratPowNat r j * fFine (j + s))
          = (ratPowNat r s)⁻¹ * sumRat (2 * M) (fun j => ratPowNat r j * fFine j))
       ∧ (sumRat (2 * M) (fun j => ratPowNat r j * fFineNeg j)
          = ratPowNat r s * sumRat (2 * M) (fun j => ratPowNat r j * fFine j))
       ∧ (((r - 1) / Z) *
            (sumRat (2 * M) (fun j => ratPowNat r j * fFine (j + s))
             + sumRat (2 * M) (fun j => ratPowNat r j * fFineNeg j))
          = (r * r - 1) * sumRat M (fun k => ratPowNat (r * r) k * f k))) := by
  dsimp only
  have hsplit : (r - 1) * sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2))
      = (r * r - 1) * sumRat M (fun k => ratPowNat (r * r) k * f k) := by
    clear hs
    induction M with
    | zero => simp [sumRat]
    | succ m ih =>
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m, sumRat, sumRat, sumRat]
      have hd1 : (2 * m) / 2 = m := by omega
      have hd2 : (2 * m + 1) / 2 = m := by omega
      rw [hd1, hd2]
      have hp1 : ratPowNat r (2 * m) = ratPowNat (r * r) m := ratPowNat_two_mul r m
      have hp2 : ratPowNat r (2 * m + 1) = ratPowNat (r * r) m * r := by
        rw [ratPowNat, hp1]
      rw [hp1, hp2]
      grind
  have hpow_ne : ∀ k : Nat, ratPowNat r k ≠ 0 := by
    intro k
    induction k with
    | zero => simp [ratPowNat]
    | succ m ih => simp only [ratPowNat]; exact rat_mul_ne_zero ih hr
  refine ⟨hsplit, ?_⟩
  intro hlo hhi
  have hhi_out : ∀ j, 2 * M ≤ j → f (j / 2) = 0 := fun j hj => hhi j (by omega)
  -- Helper: split sumRat (a + b) g = sumRat a g + sumRat b (fun k => g (a + k))
  have hsum_split : ∀ (a b : Nat) (g : Nat → Rat),
      sumRat (a + b) g = sumRat a g + sumRat b (fun k => g (a + k)) := by
    intro a b g
    induction b with
    | zero => simp [sumRat]; grind
    | succ t iht =>
      rw [Nat.add_succ, sumRat, sumRat, iht]; grind
  -- Part (ii): Positive shift (+s)
  have hpos : sumRat (2 * M) (fun j => ratPowNat r j * f ((j + s) / 2))
      = (ratPowNat r s)⁻¹ * sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2)) := by
    have hshift_mul : ratPowNat r s * sumRat (2 * M) (fun j => ratPowNat r j * f ((j + s) / 2))
        = sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2)) := by
      rw [← sumRat_mul_left]
      have hpad_right : sumRat (2 * M + s) (fun j => ratPowNat r j * f (j / 2))
          = sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2)) := by
        rw [hsum_split]
        have hz : sumRat s (fun k => ratPowNat r (2 * M + k) * f ((2 * M + k) / 2)) = 0 := by
          have h1 : sumRat s (fun k => ratPowNat r (2 * M + k) * f ((2 * M + k) / 2))
              = sumRat s (fun _ => 0) := by
            apply sumRat_congr; intro k _; rw [hhi_out (2 * M + k) (by omega)]; grind
          rw [h1, sumRat_zero]
        rw [hz]; grind
      have hhead_zero : sumRat s (fun j => ratPowNat r j * f (j / 2)) = 0 := by
        have h1 : sumRat s (fun j => ratPowNat r j * f (j / 2)) = sumRat s (fun _ => 0) := by
          apply sumRat_congr; intro j hj; rw [hlo j hj]; grind
        rw [h1, sumRat_zero]
      have hcomm : 2 * M + s = s + 2 * M := by omega
      have hcomb := hsum_split s (2 * M) (fun j => ratPowNat r j * f (j / 2))
      rw [← hcomm, hpad_right, hhead_zero] at hcomb
      have hLHS : sumRat (2 * M) (fun j => ratPowNat r s * (ratPowNat r j * f ((j + s) / 2)))
          = sumRat (2 * M) (fun k => ratPowNat r (s + k) * f ((s + k) / 2)) := by
        apply sumRat_congr; intro k _
        have hk : k + s = s + k := by omega
        rw [hk, ratPowNat_add]; grind
      rw [hLHS]; grind
    have hpsne := hpow_ne s
    calc
      sumRat (2 * M) (fun j => ratPowNat r j * f ((j + s) / 2))
          = ((ratPowNat r s)⁻¹ * ratPowNat r s)
            * sumRat (2 * M) (fun j => ratPowNat r j * f ((j + s) / 2)) := by
            rw [Rat.inv_mul_cancel _ hpsne]; grind
      _ = (ratPowNat r s)⁻¹ * (ratPowNat r s * sumRat (2 * M) (fun j => ratPowNat r j * f ((j + s) / 2))) := by
            grind
      _ = (ratPowNat r s)⁻¹ * sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2)) := by
            rw [hshift_mul]
  -- Part (iii): Negative shift (-s)
  have hneg : sumRat (2 * M) (fun j => ratPowNat r j * (if j < s then 0 else f ((j - s) / 2)))
      = ratPowNat r s * sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2)) := by
    have h2M : 2 * M = s + (2 * M - s) := by omega
    have hsp1 := hsum_split s (2 * M - s) (fun j => ratPowNat r j * (if j < s then 0 else f ((j - s) / 2)))
    rw [← h2M] at hsp1
    have hhead : sumRat s (fun j => ratPowNat r j * (if j < s then 0 else f ((j - s) / 2))) = 0 := by
      have h1 : sumRat s (fun j => ratPowNat r j * (if j < s then 0 else f ((j - s) / 2)))
          = sumRat s (fun _ => 0) := by
        apply sumRat_congr; intro j hj; simp [hj]
      rw [h1, sumRat_zero]
    have hbody : sumRat (2 * M - s) (fun k => ratPowNat r (s + k) * (if s + k < s then 0 else f ((s + k - s) / 2)))
        = ratPowNat r s * sumRat (2 * M - s) (fun k => ratPowNat r k * f (k / 2)) := by
      rw [← sumRat_mul_left]
      apply sumRat_congr; intro k _
      have hnotlt : ¬ (s + k < s) := by omega
      have hsub : s + k - s = k := by omega
      simp only [hnotlt, ↓reduceIte, hsub, ratPowNat_add]
      grind
    have htail : sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2))
        = sumRat (2 * M - s) (fun j => ratPowNat r j * f (j / 2)) := by
      have h2M2 : 2 * M = (2 * M - s) + s := by omega
      have hsp2 := hsum_split (2 * M - s) s (fun j => ratPowNat r j * f (j / 2))
      rw [← h2M2] at hsp2
      have htz : sumRat s (fun k => ratPowNat r (2 * M - s + k) * f ((2 * M - s + k) / 2)) = 0 := by
        have h1 : sumRat s (fun k => ratPowNat r (2 * M - s + k) * f ((2 * M - s + k) / 2))
            = sumRat s (fun _ => 0) := by
          apply sumRat_congr; intro k _
          rw [hhi (2 * M - s + k) (by omega)]; grind
        rw [h1, sumRat_zero]
      rw [htz] at hsp2; grind
    rw [hsp1, hhead, hbody, ← htail]; grind
  -- Part (iv): Exact 2-branch shifted trace compatibility combining (i)-(iii)!
  refine ⟨hpos, hneg, ?_⟩
  rw [hpos, hneg]
  let S_fine := sumRat (2 * M) (fun j => ratPowNat r j * f (j / 2))
  let Z := ratPowNat r s + (ratPowNat r s)⁻¹
  change ((r - 1) / Z) * ((ratPowNat r s)⁻¹ * S_fine + ratPowNat r s * S_fine)
      = (r * r - 1) * sumRat M (fun k => ratPowNat (r * r) k * f k)
  have hsum_Z : (ratPowNat r s)⁻¹ * S_fine + ratPowNat r s * S_fine = Z * S_fine := by
    simp only [Z]; grind
  rw [hsum_Z]
  have hcancel : ((r - 1) / Z) * (Z * S_fine) = (r - 1) * S_fine := by
    rw [Rat.div_def]
    calc
      ((r - 1) * Z⁻¹) * (Z * S_fine) = (r - 1) * ((Z⁻¹ * Z) * S_fine) := by grind
      _ = (r - 1) * (1 * S_fine) := by rw [Rat.inv_mul_cancel Z hZne]
      _ = (r - 1) * S_fine := by grind
  rw [hcancel]
  exact hsplit

def m2CommQ (A B : M2Q) : M2Q := fun i j => CRat.sub (m2MulQ A B i j) (m2MulQ B A i j)

def m2LadderQ : M2Q := fun i j =>
  match i.val, j.val with | 0, 1 => CRat.one | _, _ => CRat.zero

/-- Theorem 12 (Exact Center Dissolution & Resonance Criterion, Theorem 4(4)):
    (i)   A central scalar diag(u, u) commutes with every 2x2 operator M over Q[i].
    (ii)  For any diagonal phase factor diag(u0, u1) and ladder b = |0><1|,
          all four matrix entries of [diag(u0, u1), b] are explicitly certified:
          (0,1) = u0 - u1, and (0,0) = (1,0) = (1,1) = 0.
    (iii) Consequently, [diag(u0, u1), b] = 0 (all entries zero) iff u0 = u1
          (quantifying both center dissolution when u0 != u1 and discrete-t resonance
          when u0 = u1). -/
theorem thm12_center_dissolution_and_resonance (u u0 u1 : CRat) (M : M2Q) :
    (∀ i j, m2CommQ (m2DiagQ u u) M i j = CRat.zero)
    ∧ (m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨0, by omega⟩ ⟨1, by omega⟩ = CRat.sub u0 u1
       ∧ m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨0, by omega⟩ ⟨0, by omega⟩ = CRat.zero
       ∧ m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨1, by omega⟩ ⟨0, by omega⟩ = CRat.zero
       ∧ m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨1, by omega⟩ ⟨1, by omega⟩ = CRat.zero)
    ∧ ((∀ i j, m2CommQ (m2DiagQ u0 u1) m2LadderQ i j = CRat.zero) ↔ u0 = u1) := by
  have hcent : ∀ i j, m2CommQ (m2DiagQ u u) M i j = CRat.zero := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simp [m2CommQ, m2MulQ, m2DiagQ, CRat.add, CRat.sub, CRat.mul, CRat.zero]; constructor <;> grind
  have h01 : m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨0, by omega⟩ ⟨1, by omega⟩ = CRat.sub u0 u1 := by
    cases u0; cases u1
    simp [m2CommQ, m2MulQ, m2DiagQ, m2LadderQ, CRat.add, CRat.sub, CRat.mul, CRat.one, CRat.zero]
    constructor <;> grind
  have h00 : m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨0, by omega⟩ ⟨0, by omega⟩ = CRat.zero := by
    cases u0; cases u1
    simp [m2CommQ, m2MulQ, m2DiagQ, m2LadderQ, CRat.add, CRat.sub, CRat.mul, CRat.one, CRat.zero]
    constructor <;> grind
  have h10 : m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨1, by omega⟩ ⟨0, by omega⟩ = CRat.zero := by
    cases u0; cases u1
    simp [m2CommQ, m2MulQ, m2DiagQ, m2LadderQ, CRat.add, CRat.sub, CRat.mul, CRat.zero]
    constructor <;> grind
  have h11 : m2CommQ (m2DiagQ u0 u1) m2LadderQ ⟨1, by omega⟩ ⟨1, by omega⟩ = CRat.zero := by
    cases u0; cases u1
    simp [m2CommQ, m2MulQ, m2DiagQ, m2LadderQ, CRat.add, CRat.sub, CRat.mul, CRat.one, CRat.zero]
    constructor <;> grind
  refine ⟨hcent, ⟨h01, h00, h10, h11⟩, ?_⟩
  constructor
  · intro hall
    have h := hall ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [h01] at h
    cases u0; cases u1
    simp only [CRat.sub, CRat.zero, CRat.mk.injEq] at h ⊢
    constructor <;> grind
  · intro heq i j
    subst heq
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact h00
    | ⟨0, _⟩, ⟨1, _⟩ =>
      rw [h01]; cases u0; simp [CRat.sub, CRat.zero]; constructor <;> grind
    | ⟨1, _⟩, ⟨0, _⟩ => exact h10
    | ⟨1, _⟩, ⟨1, _⟩ => exact h11

end CrossedProductKrylovHorizons

-- Axiom integrity audit (standard Lean core axioms only; zero sorryAx, zero Lean.ofReduceBool):
#print axioms CrossedProductKrylovHorizons.thm01_iterated_ad_bare_invariance
#print axioms CrossedProductKrylovHorizons.thm02_dressing_sign_table
#print axioms CrossedProductKrylovHorizons.thm03_commensurability_and_irrationality
#print axioms CrossedProductKrylovHorizons.thm04_exact_sine_correlator_factorization
#print axioms CrossedProductKrylovHorizons.thm05_modular_centered_seminorm_unbounded_rat
#print axioms CrossedProductKrylovHorizons.thm06_su11_commutator_and_rational_hyperbolic
#print axioms CrossedProductKrylovHorizons.thm07_general_n_single_port_and_real_shear_blindness
#print axioms CrossedProductKrylovHorizons.thm08_rank2_helicity_escape_and_jacobi_flip
#print axioms CrossedProductKrylovHorizons.thm09_volterra_resolvent_and_kd_bound
#print axioms CrossedProductKrylovHorizons.thm10_dmv_positivity_cutoff_exact
#print axioms CrossedProductKrylovHorizons.thm11_dyadic_grid_trace_compatibility
#print axioms CrossedProductKrylovHorizons.thm12_center_dissolution_and_resonance
