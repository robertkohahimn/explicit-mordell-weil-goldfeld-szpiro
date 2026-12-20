/-
  ExplicitMordellWeilGoldfeldSzpiro.lean
  ======================================
  Formalization in Lean 4 / Mathlib (v4.33.1) of the core positivity certificates,
  analytic kernel inequalities, pure-algebraic AGM period lower bounds, additive-prime
  valuation lemmas, and conditional end-to-end assemblies for Paper IX:

    "Explicit Brumer-Mestre-Bober Mordell-Weil Rank Bounds, High-Rank Conductor
     Lower Bounds, and Explicit Goldfeld-Szpiro Bounds in Ranks 0 and 1"
    (Minh Khoa Pham, 2026)

  Zero `sorry`, zero warnings, zero `native_decide`, zero custom axioms.
-/
import Mathlib

namespace ExplicitMordellWeilGoldfeldSzpiro

open Finset Real

/-! ## Section 1: Pillar A — Positive-Definite Kernels & Weil Rank Bounds -/

/-- The normalized Fejér kernel `F_T(x) = max(1 - |x| / T, 0)`. -/
noncomputable def fejerKernel (T x : ℝ) : ℝ :=
  max (1 - |x| / T) 0

/-- The Fourier transform of the normalized Fejér kernel:
    `Fhat_T(t) = 4 sin^2(T t / 2) / (T t^2)` for `t ≠ 0`, and `T` at `t = 0`. -/
noncomputable def fejerHat (T t : ℝ) : ℝ :=
  if t = 0 then T else 4 * (Real.sin (T * t / 2)) ^ 2 / (T * t ^ 2)

theorem fejerKernel_nonneg (T x : ℝ) : 0 ≤ fejerKernel T x :=
  le_max_right _ _

theorem fejerKernel_even (T x : ℝ) : fejerKernel T (-x) = fejerKernel T x := by
  simp [fejerKernel]

theorem fejerKernel_at_zero (T : ℝ) : fejerKernel T 0 = 1 := by
  simp [fejerKernel]

theorem fejerKernel_le_one {T : ℝ} (hT : 0 < T) (x : ℝ) : fejerKernel T x ≤ 1 := by
  unfold fejerKernel
  apply max_le _ zero_le_one
  have h : 0 ≤ |x| / T := div_nonneg (abs_nonneg x) hT.le
  linarith

theorem fejerKernel_one_sub_le (T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    1 - fejerKernel T x ≤ x / T := by
  unfold fejerKernel
  rw [abs_of_nonneg hx]
  have h1 : 1 - x / T ≤ max (1 - x / T) 0 := le_max_left _ _
  linarith

theorem fejerHat_at_zero (T : ℝ) : fejerHat T 0 = T := by
  simp [fejerHat]

theorem fejerHat_nonneg {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 ≤ fejerHat T t := by
  unfold fejerHat
  split_ifs with ht
  · exact hT.le
  · positivity

/-- For any finite cosine-polynomial coefficient vector `c : Fin K → ℝ` with `c 0 = 1`
    and support half-width `T/2 > 0`, the raw convolution norm `F_0 = (T/2) ∑ c_k^2` is positive. -/
noncomputable def cosineRawNorm {K : ℕ} (T : ℝ) (c : Fin K → ℝ) : ℝ :=
  (T / 2) * ∑ k : Fin K, (c k) ^ 2

theorem cosineRawNorm_pos {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 < T)
    (c : Fin K → ℝ) (hc0 : c ⟨0, hK⟩ = 1) :
    0 < cosineRawNorm T c := by
  unfold cosineRawNorm
  have hsum_pos : 0 < ∑ k : Fin K, (c k) ^ 2 := by
    have hmem : (⟨0, hK⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
    have hge : (c ⟨0, hK⟩) ^ 2 ≤ ∑ k : Fin K, (c k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (c k)) hmem
    rw [hc0] at hge
    linarith
  positivity

/-- Convolution positivity certificate: for `F = (g * g~) / F_0`, the Fourier transform
    `Fhat(t) = |ghat(t)|^2 / F_0` is everywhere nonnegative. -/
theorem conv_hat_nonneg {F0 : ℝ} (hF0 : 0 < F0) (ghat_t : ℝ) :
    0 ≤ ghat_t ^ 2 / F0 := by
  positivity

/-- Exact zero-frequency value `Fhat(0) = (8 T / π^2) (∑ (-1)^k c_k / (2k+1))^2 / (∑ c_k^2)`. -/
noncomputable def cosineHatZero {K : ℕ} (T : ℝ) (c : Fin K → ℝ) : ℝ :=
  (8 * T / Real.pi ^ 2) *
    (∑ k : Fin K, ((-1 : ℝ) ^ (k : ℕ) * c k) / (2 * (k : ℝ) + 1)) ^ 2 /
    (∑ k : Fin K, (c k) ^ 2)

theorem cosineHatZero_nonneg {K : ℕ} {T : ℝ} (hT : 0 < T) (c : Fin K → ℝ) :
    0 ≤ cosineHatZero T c := by
  unfold cosineHatZero
  have hsum : 0 ≤ ∑ k : Fin K, (c k) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg (c k))
  positivity

/-- Prime-square worst-case bound at a good prime `p`: since `c(p^2) = a_p^2 - 2p ≥ -2p`,
    we have `-2 c(p^2) log p / p^2 ≤ 4 log p / p`. -/
theorem prime_sq_good_bound {p : ℝ} (hp : 0 < p) (ap logp : ℝ) (hlogp : 0 ≤ logp) :
    -2 * ((ap ^ 2 - 2 * p) * logp / p ^ 2) ≤ 4 * logp / p := by
  have h1 : 0 ≤ 2 * ap ^ 2 * logp / p ^ 2 := by positivity
  have h2 : -2 * ((ap ^ 2 - 2 * p) * logp / p ^ 2) =
      4 * logp / p - 2 * ap ^ 2 * logp / p ^ 2 := by
    field_simp
    ring
  linarith

/-- Prime-square worst-case bound at a bad prime `p`: since `c(p^2) = a_p^2 ≥ 0`,
    we have `-2 c(p^2) log p / p^2 ≤ 0 ≤ 4 log p / p`. -/
theorem prime_sq_bad_bound {p : ℝ} (hp : 0 < p) (ap logp : ℝ) (hlogp : 0 ≤ logp) :
    -2 * (ap ^ 2 * logp / p ^ 2) ≤ 4 * logp / p := by
  have h1 : 0 ≤ ap ^ 2 * logp / p ^ 2 := by positivity
  have h2 : 0 ≤ 4 * logp / p := by positivity
  linarith

/-- Key cancellation in the Fejér universal rank bound: with Rosser–Schoenfeld constant
    `c_theta = 1.01624`, the Gamma integral `π^2 / (3 T)` is strictly dominated by
    the `-16 c_theta / T` term from exact Stieltjes integration by parts. -/
theorem fejer_gamma_ibp_cancel {T : ℝ} (hT : 0 < T) :
    Real.pi ^ 2 / (3 * T) - 16 * (1.01624 : ℝ) / T < 0 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hnum : Real.pi ^ 2 / 3 - 16 * (1.01624 : ℝ) < 0 := by nlinarith
  have heq : Real.pi ^ 2 / (3 * T) - 16 * (1.01624 : ℝ) / T =
      (Real.pi ^ 2 / 3 - 16 * (1.01624 : ℝ)) / T := by
    field_simp
  rw [heq]
  exact div_neg_of_neg_of_pos hnum hT

/-- Conditional Weil explicit formula rank upper bound and conductor lower bound assembly.
    Inputs: `hWeil` (Weil explicit formula under `[RH26, Thm. 1.1]` + `[BSD26, Thm. 1.1]`)
    and `hNonneg` (nonnegativity of `∑_{γ ≠ 0} Fhat(γ)` from convolution positivity). -/
theorem weil_rank_and_conductor_assembly
    {r : ℕ} {logN Fhat0 gammaSum Igamma Wprimes c2pi cEuler : ℝ}
    (hFhat0 : 0 < Fhat0)
    (hNonneg : 0 ≤ gammaSum)
    (hWeil : (r : ℝ) * Fhat0 + gammaSum ≤ logN - c2pi - cEuler + Igamma + Wprimes) :
    (r : ℝ) ≤ (logN - c2pi - cEuler + Igamma + Wprimes) / Fhat0 ∧
    (r : ℝ) * Fhat0 + c2pi + cEuler - Igamma - Wprimes ≤ logN := by
  have h1 : (r : ℝ) * Fhat0 ≤ logN - c2pi - cEuler + Igamma + Wprimes := by linarith
  constructor
  · exact (le_div_iff₀ hFhat0).mpr h1
  · linarith

/-- Universal explicit Fejér rank bound assembly for all `T > 0`. -/
theorem universal_fejer_rank_assembly
    {r : ℕ} {logN T cConst : ℝ} (hT : 0 < T)
    (hBound : (r : ℝ) * T ≤ logN + 16 * (1.01624 : ℝ) * Real.exp (T / 2) / T + T +
      cConst + Real.pi ^ 2 / (3 * T) - 16 * (1.01624 : ℝ) / T) :
    (r : ℝ) < logN / T + 16 * (1.01624 : ℝ) * Real.exp (T / 2) / T ^ 2 + 1 + cConst / T := by
  have hcancel := fejer_gamma_ibp_cancel hT
  have hstrict : (r : ℝ) * T <
      logN + 16 * (1.01624 : ℝ) * Real.exp (T / 2) / T + T + cConst := by
    linarith
  have hdiv : (r : ℝ) <
      (logN + 16 * (1.01624 : ℝ) * Real.exp (T / 2) / T + T + cConst) / T :=
    (lt_div_iff₀ hT).mpr hstrict
  have hrew : (logN + 16 * (1.01624 : ℝ) * Real.exp (T / 2) / T + T + cConst) / T =
      logN / T + 16 * (1.01624 : ℝ) * Real.exp (T / 2) / T ^ 2 + 1 + cConst / T := by
    field_simp
  linarith

/-- Integer ceiling deduction for certified conductor lower bounds:
    if `log N ≥ L` and `M < exp L`, then `M + 1 ≤ N`. -/
theorem conductor_nat_lower_bound {N M : ℕ} {L : ℝ}
    (hN : 0 < N)
    (hlog : L ≤ Real.log (N : ℝ))
    (hM : (M : ℝ) < Real.exp L) :
    M + 1 ≤ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hexp : Real.exp L ≤ (N : ℝ) := by
    calc Real.exp L ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hlog
      _ = (N : ℝ) := Real.exp_log hNpos
  have hlt : (M : ℝ) < (N : ℝ) := lt_of_lt_of_le hM hexp
  exact_mod_cast (show M < N by exact_mod_cast hlt)


/-! ## Section 2: Pillar B — Chandee–Soundararajan Minorant & `L^{(r)}(E, 1)` Bounds -/

/-- Pointwise minorant inequality for the Chandee–Soundararajan test function:
    for `u ≥ 0` and `t ≠ 0`, `0 ≤ (u / (u^2 + t^2)) * (1 - cos^2(Δ t/2) / cosh^2(Δ u/2)) ≤ u / (u^2 + t^2)`. -/
theorem cs_minorant_integrand_bounds {u t Δ : ℝ} (hu : 0 ≤ u) :
    0 ≤ (u / (u ^ 2 + t ^ 2)) * (1 - (Real.cos (Δ * t / 2)) ^ 2 / (Real.cosh (Δ * u / 2)) ^ 2) ∧
    (u / (u ^ 2 + t ^ 2)) * (1 - (Real.cos (Δ * t / 2)) ^ 2 / (Real.cosh (Δ * u / 2)) ^ 2) ≤
      u / (u ^ 2 + t ^ 2) := by
  have hcos_le : (Real.cos (Δ * t / 2)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hcosh_ge : 1 ≤ Real.cosh (Δ * u / 2) := Real.one_le_cosh _
  have hcosh_sq_ge : 1 ≤ (Real.cosh (Δ * u / 2)) ^ 2 := by nlinarith
  have hcosh_sq_pos : 0 < (Real.cosh (Δ * u / 2)) ^ 2 := by linarith
  have hfrac_nonneg : 0 ≤ (Real.cos (Δ * t / 2)) ^ 2 / (Real.cosh (Δ * u / 2)) ^ 2 := by positivity
  have hfrac_le_one : (Real.cos (Δ * t / 2)) ^ 2 / (Real.cosh (Δ * u / 2)) ^ 2 ≤ 1 :=
    (div_le_one hcosh_sq_pos).mpr (le_trans hcos_le hcosh_sq_ge)
  have hbase_nonneg : 0 ≤ u / (u ^ 2 + t ^ 2) := by positivity
  constructor
  · exact mul_nonneg hbase_nonneg (by linarith)
  · calc (u / (u ^ 2 + t ^ 2)) * (1 - (Real.cos (Δ * t / 2)) ^ 2 / (Real.cosh (Δ * u / 2)) ^ 2)
        ≤ (u / (u ^ 2 + t ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hbase_nonneg
      _ = u / (u ^ 2 + t ^ 2) := mul_one _

/-- 1-line integrand bound proving `(1 - a) H(a) < 1`:
    for all real `a, w`, `sinh(2 a w) / cosh^2(w) < 2 exp(-2 (1 - a) w)`. -/
theorem cs_sinh_div_cosh_sq_lt (a w : ℝ) :
    Real.sinh (2 * a * w) / (Real.cosh w) ^ 2 < 2 * Real.exp (-2 * (1 - a) * w) := by
  have hcosh_pos : 0 < Real.cosh w := Real.cosh_pos w
  rw [div_lt_iff₀ (sq_pos_of_pos hcosh_pos)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have he1 : 0 < Real.exp (2 * w) := Real.exp_pos _
  have he2 : 0 < Real.exp (-2 * w) := Real.exp_pos _
  have he3 : 0 < Real.exp (-(2 * a * w)) := Real.exp_pos _
  have hmul : Real.exp (-2 * (1 - a) * w) * Real.exp (2 * w) = Real.exp (2 * a * w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsq : ((Real.exp w + Real.exp (-w)) / 2) ^ 2 =
      (Real.exp (2 * w) + 2 + Real.exp (-2 * w)) / 4 := by
    have h1 : Real.exp w * Real.exp w = Real.exp (2 * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-w) * Real.exp (-w) = Real.exp (-2 * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp w * Real.exp (-w) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ((Real.exp w + Real.exp (-w)) / 2) ^ 2
        = (Real.exp w * Real.exp w + 2 * (Real.exp w * Real.exp (-w)) +
           Real.exp (-w) * Real.exp (-w)) / 4 := by ring
      _ = (Real.exp (2 * w) + 2 + Real.exp (-2 * w)) / 4 := by rw [h1, h2, h3]; ring
  rw [hsq]
  have hpos_rem : 0 < Real.exp (-2 * (1 - a) * w) * (2 + Real.exp (-2 * w)) := by positivity
  have h1 : (Real.exp (2 * a * w) - Real.exp (-(2 * a * w))) / 2 < Real.exp (2 * a * w) / 2 := by
    linarith
  have h2 : Real.exp (2 * a * w) / 2 <
      2 * Real.exp (-2 * (1 - a) * w) * ((Real.exp (2 * w) + 2 + Real.exp (-2 * w)) / 4) := by
    have h3 : 2 * Real.exp (-2 * (1 - a) * w) * ((Real.exp (2 * w) + 2 + Real.exp (-2 * w)) / 4) =
        Real.exp (2 * a * w) / 2 + Real.exp (-2 * (1 - a) * w) * (2 + Real.exp (-2 * w)) / 2 := by
      linear_combination (1 / 2 : ℝ) * hmul
    linarith
  exact lt_trans h1 h2

/-- 2-line algebraic core of the sharp kernel upper bound `(1 - a) H(a) ≤ (2 log 2) a`:
    from `H(a) ≤ 2 a log 2 + 2 a^3 / (1 - a^2)` and `a / (1 + a) ≤ 1/2 < log 2`,
    it follows immediately that `(1 - a) H(a) ≤ (2 log 2) a` for all `a ∈ [0, 1)`. -/
theorem cs_kernel_linear_bound_step {a H_a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hH : H_a ≤ 2 * a * Real.log 2 + 2 * a ^ 3 / (1 - a ^ 2)) :
    (1 - a) * H_a ≤ (2 * Real.log 2) * a := by
  have h1ma : 0 < 1 - a := by linarith
  have h1pa : 0 < 1 + a := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hfrac : a / (1 + a) < 1 / 2 := by
    rw [div_lt_div_iff₀ h1pa (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmul : (1 - a) * (2 * a * Real.log 2 + 2 * a ^ 3 / (1 - a ^ 2)) =
      (2 * Real.log 2) * a - 2 * a ^ 2 * (Real.log 2 - a / (1 + a)) := by
    have hne1 : (1 - a ^ 2 : ℝ) ≠ 0 := by nlinarith
    have hne2 : (1 + a : ℝ) ≠ 0 := ne_of_gt h1pa
    field_simp
    ring
  have hnonneg : 0 ≤ 2 * a ^ 2 * (Real.log 2 - a / (1 + a)) := by
    have hdiff : 0 ≤ Real.log 2 - a / (1 + a) := by linarith
    positivity
  calc (1 - a) * H_a
      ≤ (1 - a) * (2 * a * Real.log 2 + 2 * a ^ 3 / (1 - a ^ 2)) :=
        mul_le_mul_of_nonneg_left hH h1ma.le
    _ = (2 * Real.log 2) * a - 2 * a ^ 2 * (Real.log 2 - a / (1 + a)) := hmul
    _ ≤ (2 * Real.log 2) * a := by linarith

/-- Assembly of the two-sided Chandee–Soundararajan kernel bound:
    `0 ≤ 2 x G_{∞,Δ}(x) ≤ min(1, (2 log 2) (1 - x/Δ))` for `x ∈ (0, Δ]`. -/
theorem cs_two_x_G_min_bound {x Δ Gval : ℝ} (hx : 0 < x)
    (hG0 : 0 ≤ Gval)
    (h1 : 2 * x * Gval ≤ 1)
    (h2 : 2 * x * Gval ≤ (2 * Real.log 2) * (1 - x / Δ)) :
    0 ≤ 2 * x * Gval ∧ 2 * x * Gval ≤ min 1 ((2 * Real.log 2) * (1 - x / Δ)) := by
  exact ⟨by positivity, le_min h1 h2⟩

/-- 1-line integrand bound proving `φ'(a) ≤ 2 log 2` in the proof of `C_Γ(Δ) < 0`:
    for `t ∈ (0, 1]` and `a ∈ [0, 1]`, `(2 + t) t^(1 - a) - t^a ≤ 2`. -/
theorem cs_phi_deriv_numerator_le_two {t a : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ha1 : a ≤ 1) :
    (2 + t) * t ^ (1 - a) - t ^ a ≤ 2 := by
  have h1 : t ^ (1 - a) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
  have h2 : t ≤ t ^ a := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ a := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ha1
  nlinarith

/-- 3-line proof that the Chandee–Soundararajan Gamma constant `C_Γ(Δ)` is strictly negative
    for every `Δ ≥ 1`, using `2 log(2π) + 2 γ_Euler > 4.83 > 3.31 > π^2 / 3`. -/
theorem cs_C_gamma_neg {Δ γ_E C_gam : ℝ} (hΔ : 1 ≤ Δ)
    (hγ : (0.577 : ℝ) ≤ γ_E)
    (hC : C_gam ≤ (Real.log 2 / Δ) * (-2 * Real.log (2 * Real.pi) - 2 * γ_E + Real.pi ^ 2 / (3 * Δ))) :
    C_gam < 0 := by
  have hΔpos : 0 < Δ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h2pi_gt : Real.exp (1.8 : ℝ) < 2 * Real.pi := by
    have hexp : Real.exp (1.8 : ℝ) < 6.06 := by
      have h1 : Real.exp (0.9 : ℝ) < 2.46 := by
        have := Real.exp_bound (x := (0.9 : ℝ)) (n := 6) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith [(abs_le.mp this).2]
      have h2 : Real.exp (1.8 : ℝ) = Real.exp (0.9 : ℝ) * Real.exp (0.9 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [h2]
      have hpos : 0 < Real.exp (0.9 : ℝ) := Real.exp_pos _
      nlinarith
    linarith
  have hlog2pi : (1.8 : ℝ) < Real.log (2 * Real.pi) := by
    rw [← Real.log_exp (1.8 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) h2pi_gt
  have hpi_sq_div : Real.pi ^ 2 / (3 * Δ) ≤ Real.pi ^ 2 / 3 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    linarith
  have hinner : -2 * Real.log (2 * Real.pi) - 2 * γ_E + Real.pi ^ 2 / (3 * Δ) < 0 := by
    nlinarith
  have hfac : 0 < Real.log 2 / Δ := div_pos hlog2 hΔpos
  have hprod : (Real.log 2 / Δ) * (-2 * Real.log (2 * Real.pi) - 2 * γ_E + Real.pi ^ 2 / (3 * Δ)) < 0 :=
    mul_neg_of_pos_of_neg hfac hinner
  exact lt_of_le_of_lt hC hprod

/-- Exact cancellation of the boundary `√2 / (2 log 2)` term in the `k = 1` prime integral
    of Pillar B. -/
theorem cs_k1_boundary_cancel :
    Real.sqrt 2 / (2 * Real.log 2) - Real.sqrt 2 / Real.log 2 =
      -Real.sqrt 2 / (2 * Real.log 2) := by
  have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp
  ring

/-- Conditional Pillar B assembly: combines the `σ → ∞` Hadamard-minorant bound with
    `C_Γ(Δ) < 0` to bound `log(L^{(r)}(E, 1) / r!)` for `r ∈ {0, 1}`. -/
theorem pillar_B_log_L_bound_assembly
    {logL logN Δ Cgam C0 primeBound : ℝ} {r : ℕ}
    (hCgam : Cgam < 0)
    (hCS : logL ≤ (Real.log 2 / Δ) * logN + Cgam + (r : ℝ) * (Real.log (Δ / 2) + C0) + primeBound) :
    logL < (Real.log 2 / Δ) * logN + (r : ℝ) * (Real.log (Δ / 2) + C0) + primeBound := by
  linarith


/-! ## Section 3: Pillar C — Pure-Algebraic AGM Real-Period Lower Bound -/

/-- For normalized Weierstrass invariants `|a| ≤ 1`, `|b| ≤ 1` with nonzero discriminant
    `a^3 ≠ b^2`, the depressed cubic `4 u^3 - (a/12) u - b/216` is strictly positive
    for every `u ≥ 1/6`. Consequently, its largest real root satisfies `e_1 < 1/6`. -/
theorem depressed_cubic_pos_of_ge_sixth {a b u : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hdisc : a ^ 3 ≠ b ^ 2) (hu : (1 / 6 : ℝ) ≤ u) :
    0 < 4 * u ^ 3 - (a / 12) * u - b / 216 := by
  have ha_le : a ≤ 1 := (abs_le.mp ha).2
  have hb_le : b ≤ 1 := (abs_le.mp hb).2
  have hfac : 4 * u ^ 3 - (1 / 12 : ℝ) * u - 1 / 216 =
      (u - 1 / 6) * (4 * u ^ 2 + (2 / 3) * u + 1 / 36) := by ring
  have hge : 4 * u ^ 3 - (1 / 12 : ℝ) * u - 1 / 216 ≤
      4 * u ^ 3 - (a / 12) * u - b / 216 := by nlinarith
  rcases eq_or_lt_of_le hu with rfl | hgt
  · by_contra hle
    push Not at hle
    have hval : 4 * (1 / 6 : ℝ) ^ 3 - (a / 12) * (1 / 6) - b / 216 =
        (4 - 3 * a - b) / 216 := by ring
    rw [hval] at hle
    have ha1 : a = 1 := by linarith
    have hb1 : b = 1 := by linarith
    exact hdisc (by rw [ha1, hb1]; norm_num)
  · have hpos : 0 < (u - 1 / 6) * (4 * u ^ 2 + (2 / 3) * u + 1 / 36) := by nlinarith
    linarith

/-- Any real root `e_1` of `4 u^3 - (a/12) u - b/216 = 0` with `|a|, |b| ≤ 1` and `a^3 ≠ b^2`
    satisfies `e_1 < 1/6`. -/
theorem largest_root_lt_sixth {a b e1 : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hdisc : a ^ 3 ≠ b ^ 2)
    (hroot : 4 * e1 ^ 3 - (a / 12) * e1 - b / 216 = 0) :
    e1 < 1 / 6 := by
  by_contra hge
  push Not at hge
  have hpos := depressed_cubic_pos_of_ge_sixth ha hb hdisc hge
  linarith

/-- Any real root `e_1` of `4 u^3 - (a/12) u - b/216 = 0` with `|a|, |b| ≤ 1` and `a^3 ≠ b^2`
    also satisfies `-1/6 < e_1`. -/
theorem root_gt_neg_sixth {a b e1 : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hdisc : a ^ 3 ≠ b ^ 2)
    (hroot : 4 * e1 ^ 3 - (a / 12) * e1 - b / 216 = 0) :
    -(1 / 6 : ℝ) < e1 := by
  have hneg : 4 * (-e1) ^ 3 - (a / 12) * (-e1) - (-b) / 216 = 0 := by linarith
  have hb' : |-b| ≤ 1 := by simpa using hb
  have hdisc' : a ^ 3 ≠ (-b) ^ 2 := by simpa using hdisc
  have hlt := largest_root_lt_sixth ha hb' hdisc' hneg
  linarith

/-- Arithmetic-mean vs. root-mean-square bound: `((x + y)/2)^2 ≤ (x^2 + y^2)/2`. -/
theorem am_sq_le_rms_sq (x y : ℝ) : ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- Case `Δ_E > 0` (`c_∞ = 2`): given real roots `e_1 > e_2 > e_3` with `e_1 + e_2 + e_3 = 0`
    and `e_1 < 1/6`, the AGM denominator satisfies `AGM ≤ √(3 e_1 / 2) < 1/2`,
    yielding `Ω_E = 2 ω_1 > 4 π H_E^{-1/12}`. -/
theorem period_pos_disc_bound {e1 e2 e3 agm H_E Ω_E : ℝ}
    (hsum : e1 + e2 + e3 = 0)
    (he1 : e1 < 1 / 6)
    (hagm_pos : 0 < agm)
    (hagm_le : agm ≤ (Real.sqrt (e1 - e3) + Real.sqrt (e1 - e2)) / 2)
    (hd2 : 0 ≤ e1 - e2) (hd3 : 0 ≤ e1 - e3)
    (hH : 0 < H_E)
    (hΩ : Ω_E = 2 * (Real.pi / agm) * H_E ^ (-(1 / 12 : ℝ))) :
    4 * Real.pi * H_E ^ (-(1 / 12 : ℝ)) < Ω_E := by
  have hagm_sq : agm ^ 2 ≤ ((e1 - e3) + (e1 - e2)) / 2 := by
    calc agm ^ 2 ≤ ((Real.sqrt (e1 - e3) + Real.sqrt (e1 - e2)) / 2) ^ 2 :=
          pow_le_pow_left₀ hagm_pos.le hagm_le 2
      _ ≤ ((Real.sqrt (e1 - e3)) ^ 2 + (Real.sqrt (e1 - e2)) ^ 2) / 2 := am_sq_le_rms_sq _ _
      _ = ((e1 - e3) + (e1 - e2)) / 2 := by rw [Real.sq_sqrt hd3, Real.sq_sqrt hd2]
  have h3e1 : ((e1 - e3) + (e1 - e2)) / 2 = 3 * e1 / 2 := by linarith
  rw [h3e1] at hagm_sq
  have hagm_lt : agm < 1 / 2 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hHp : 0 < H_E ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hH _
  have hinv : 2 < 1 / agm := by
    rw [lt_div_iff₀ hagm_pos]
    linarith
  rw [hΩ]
  have h1 : 4 * Real.pi < 2 * (Real.pi / agm) := by
    have : 2 * (Real.pi / agm) = 2 * Real.pi * (1 / agm) := by ring
    rw [this]
    nlinarith
  exact mul_lt_mul_of_pos_right h1 hHp

/-- Subcase 2a (`-1/6 < e_1 ≤ 1/10`) of the pure-algebraic polynomial bound for `Δ_E < 0`. -/
theorem period_neg_disc_Q_small {a e1 : ℝ}
    (ha_ge : -1 ≤ a) (he1_lo : -(1 / 6 : ℝ) < e1) (he1_hi : e1 ≤ 1 / 10) :
    (99 / 4 : ℝ) * e1 ^ 2 + 3 * e1 - 1 - 3 * a / 16 < 0 := by
  nlinarith

/-- Subcase 2b (`1/10 < e_1 < 1/6`) of the pure-algebraic polynomial bound for `Δ_E < 0`:
    uses `4 e_1 Q(e_1, a) ≤ (e_1 - 1/6)(63 e_1^2 + (45/2) e_1 - 1/4) < 0`. -/
theorem period_neg_disc_Q_large {a b e1 : ℝ}
    (hb_le : b ≤ 1) (he1_lo : (1 / 10 : ℝ) < e1) (he1_hi : e1 < 1 / 6)
    (hroot : 4 * e1 ^ 3 - (a / 12) * e1 - b / 216 = 0) :
    (99 / 4 : ℝ) * e1 ^ 2 + 3 * e1 - 1 - 3 * a / 16 < 0 := by
  have hae1 : a * e1 = 48 * e1 ^ 3 - b / 18 := by linarith
  have h4e1 : 4 * e1 * ((99 / 4 : ℝ) * e1 ^ 2 + 3 * e1 - 1 - 3 * a / 16) =
      99 * e1 ^ 3 + 12 * e1 ^ 2 - 4 * e1 - (3 / 4 : ℝ) * (a * e1) := by ring
  have hstep : 99 * e1 ^ 3 + 12 * e1 ^ 2 - 4 * e1 - (3 / 4 : ℝ) * (a * e1) ≤
      (e1 - 1 / 6) * (63 * e1 ^ 2 + (45 / 2 : ℝ) * e1 - 1 / 4) := by
    rw [hae1]
    nlinarith
  have hprod_neg : (e1 - 1 / 6) * (63 * e1 ^ 2 + (45 / 2 : ℝ) * e1 - 1 / 4) < 0 := by
    have hfac1 : e1 - 1 / 6 < 0 := by linarith
    have hfac2 : 0 < 63 * e1 ^ 2 + (45 / 2 : ℝ) * e1 - 1 / 4 := by nlinarith
    exact mul_neg_of_neg_of_pos hfac1 hfac2
  have h4pos : 0 < 4 * e1 := by linarith
  nlinarith

/-- Full Case `Δ_E < 0` (`c_∞ = 1`): proves `3 s + (3/2) e_1 < 1` and hence
    `AGM(2 √s, √(2s + 3e_1)) < 1`, yielding `Ω_E = ω_1 > 2 π H_E^{-1/12}`. -/
theorem period_neg_disc_bound {a b e1 s agm H_E Ω_E : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hdisc : a ^ 3 ≠ b ^ 2)
    (hroot : 4 * e1 ^ 3 - (a / 12) * e1 - b / 216 = 0)
    (hs_pos : 0 < s) (hs_sq : s ^ 2 = 3 * e1 ^ 2 - a / 48)
    (h2s3e : 0 ≤ 2 * s + 3 * e1)
    (hagm_pos : 0 < agm)
    (hagm_le : agm ≤ (2 * Real.sqrt s + Real.sqrt (2 * s + 3 * e1)) / 2)
    (hH : 0 < H_E)
    (hΩ : Ω_E = (2 * Real.pi / agm) * H_E ^ (-(1 / 12 : ℝ))) :
    2 * Real.pi * H_E ^ (-(1 / 12 : ℝ)) < Ω_E := by
  have he1_hi : e1 < 1 / 6 := largest_root_lt_sixth ha hb hdisc hroot
  have he1_lo : -(1 / 6 : ℝ) < e1 := root_gt_neg_sixth ha hb hdisc hroot
  have hQ : (99 / 4 : ℝ) * e1 ^ 2 + 3 * e1 - 1 - 3 * a / 16 < 0 := by
    by_cases h : e1 ≤ 1 / 10
    · exact period_neg_disc_Q_small (abs_le.mp ha).1 he1_lo h
    · push Not at h
      exact period_neg_disc_Q_large (abs_le.mp hb).2 h he1_hi hroot
  have h3s_lt : 3 * s + (3 / 2 : ℝ) * e1 < 1 := by
    have hrhs : 0 < 1 - (3 / 2 : ℝ) * e1 := by linarith
    have hsq : (3 * s) ^ 2 < (1 - (3 / 2 : ℝ) * e1) ^ 2 := by
      have : (3 * s) ^ 2 = 9 * s ^ 2 := by ring
      rw [this, hs_sq]
      nlinarith
    nlinarith
  have hagm_sq : agm ^ 2 ≤ 3 * s + (3 / 2 : ℝ) * e1 := by
    calc agm ^ 2 ≤ ((2 * Real.sqrt s + Real.sqrt (2 * s + 3 * e1)) / 2) ^ 2 :=
          pow_le_pow_left₀ hagm_pos.le hagm_le 2
      _ ≤ ((2 * Real.sqrt s) ^ 2 + (Real.sqrt (2 * s + 3 * e1)) ^ 2) / 2 := am_sq_le_rms_sq _ _
      _ = (4 * s + (2 * s + 3 * e1)) / 2 := by
          have h1 : (2 * Real.sqrt s) ^ 2 = 4 * s := by
            rw [mul_pow, Real.sq_sqrt hs_pos.le]; norm_num
          rw [h1, Real.sq_sqrt h2s3e]
      _ = 3 * s + (3 / 2 : ℝ) * e1 := by ring
  have hagm_lt : agm < 1 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hHp : 0 < H_E ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hH _
  have hinv : 1 < 1 / agm := (one_lt_div hagm_pos).mpr hagm_lt
  rw [hΩ]
  have h1 : 2 * Real.pi < 2 * Real.pi / agm := by
    have : 2 * Real.pi / agm = 2 * Real.pi * (1 / agm) := by ring
    rw [this]
    nlinarith
  exact mul_lt_mul_of_pos_right h1 hHp

/-- Reciprocal period upper bound `256 / Ω_E < η_E H_E^{1/12}` from `Ω_E > c_Ω H_E^{-1/12}`. -/
theorem period_reciprocal_upper_bound {Ω_E H_E cΩ : ℝ}
    (hH : 0 < H_E) (hcΩ : 0 < cΩ)
    (hΩ : cΩ * H_E ^ (-(1 / 12 : ℝ)) < Ω_E) :
    256 / Ω_E < (256 / cΩ) * H_E ^ (1 / 12 : ℝ) := by
  have hHp_neg : 0 < H_E ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hH _
  have hΩpos : 0 < Ω_E := lt_trans (mul_pos hcΩ hHp_neg) hΩ
  have hprod : H_E ^ (-(1 / 12 : ℝ)) * H_E ^ (1 / 12 : ℝ) = 1 := by
    rw [← Real.rpow_add hH]
    norm_num
  rw [div_lt_iff₀ hΩpos]
  calc (256 : ℝ) = (256 / cΩ) * cΩ := by field_simp
    _ = (256 / cΩ) * cΩ * (H_E ^ (-(1 / 12 : ℝ)) * H_E ^ (1 / 12 : ℝ)) := by rw [hprod, mul_one]
    _ = (256 / cΩ) * H_E ^ (1 / 12 : ℝ) * (cΩ * H_E ^ (-(1 / 12 : ℝ))) := by ring
    _ < (256 / cΩ) * H_E ^ (1 / 12 : ℝ) * Ω_E :=
        mul_lt_mul_of_pos_left hΩ (by positivity)


/-! ## Section 4: Pillar C — Additive-Prime Valuation Lemmas & Tiers 1–3 Assemblies -/

/-- Exact local additive-prime valuation lemma at every prime `p ≥ 5`:
    if `u = v_p(c_4)` and `w = v_p(c_6)` satisfy minimality (`u ≤ 3 ∨ w ≤ 5`),
    then `min(3 u, 2 w) ≤ u + w + 1`, hence `v_p(g · rad(ABC)) ≤ u + w + 2 = v_p(|c_4 c_6| N_E)`. -/
theorem additive_prime_val_bound_ge5 (u w : ℕ) (hmin : u ≤ 3 ∨ w ≤ 5) :
    min (3 * u) (2 * w) ≤ u + w + 1 := by
  omega

/-- Exact local minimality valuation lemma at `p = 2`:
    since `v_2(c_4) ≤ 7 ∨ v_2(c_6) ≤ 10`, we have `min(3 u, 2 w) ≤ u + w + 3`. -/
theorem additive_prime_val_bound_p2 (u w : ℕ) (hmin : u ≤ 7 ∨ w ≤ 10) :
    min (3 * u) (2 * w) ≤ u + w + 3 := by
  omega

/-- Exact local minimality valuation lemma at `p = 3`:
    since `v_3(c_4) ≤ 4 ∨ v_3(c_6) ≤ 8`, we have `min(3 u, 2 w) ≤ u + w + 3`. -/
theorem additive_prime_val_bound_p3 (u w : ℕ) (hmin : u ≤ 4 ∨ w ≤ 8) :
    min (3 * u) (2 * w) ≤ u + w + 3 := by
  omega

/-- Algebraic exponent reduction from `[OAI-abc]` to Szpiro's height bound:
    if `H ≤ K (1296 N H^{5/6})^{1 + ε}` with `0 < ε < 1/5`, then
    `H ≤ (K · 1296^{1+ε})^{6/(1-5ε)} · N^{6(1+ε)/(1-5ε)}`. -/
theorem abc_height_exponent_reduction {H N K ε : ℝ}
    (hH : 0 < H) (hN : 0 < N) (hK : 0 < K) (hε1 : ε < 1 / 5)
    (habc : H ≤ K * (1296 * N * H ^ (5 / 6 : ℝ)) ^ (1 + ε)) :
    H ≤ (K * (1296 : ℝ) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) *
      N ^ (6 * (1 + ε) / (1 - 5 * ε)) := by
  have hden : 0 < 1 - 5 * ε := by linarith
  have hexp_pos : 0 < (1 - 5 * ε) / 6 := by linarith
  have hinv_pos : 0 < 6 / (1 - 5 * ε) := by positivity
  have hsplit : (1296 * N * H ^ (5 / 6 : ℝ)) ^ (1 + ε) =
      (1296 : ℝ) ^ (1 + ε) * N ^ (1 + ε) * H ^ ((5 / 6 : ℝ) * (1 + ε)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hN.le,
        ← Real.rpow_mul hH.le]
  rw [hsplit] at habc
  have hHpow : H ^ ((1 - 5 * ε) / 6) * H ^ ((5 / 6 : ℝ) * (1 + ε)) = H := by
    rw [← Real.rpow_add hH]
    have hexp_eq : (1 - 5 * ε) / 6 + (5 / 6 : ℝ) * (1 + ε) = 1 := by ring
    rw [hexp_eq, Real.rpow_one]
  have hdiv : H ^ ((1 - 5 * ε) / 6) ≤ (K * (1296 : ℝ) ^ (1 + ε)) * N ^ (1 + ε) := by
    have hpos : 0 < H ^ ((5 / 6 : ℝ) * (1 + ε)) := Real.rpow_pos_of_pos hH _
    nlinarith
  have hrhs_nn : 0 ≤ (K * (1296 : ℝ) ^ (1 + ε)) * N ^ (1 + ε) := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) hdiv hinv_pos.le
  rw [← Real.rpow_mul hH.le] at hpow
  have hcancel : (1 - 5 * ε) / 6 * (6 / (1 - 5 * ε)) = 1 := by field_simp
  rw [hcancel, Real.rpow_one] at hpow
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN.le] at hpow
  have hNexp : (1 + ε) * (6 / (1 - 5 * ε)) = 6 * (1 + ε) / (1 - 5 * ε) := by ring
  rw [hNexp] at hpow
  exact hpow

/-- Tier 1 (`abc`-free) conditional assembly in rank 0:
    combines exact BSD (`[LowBSD, Thm. 1.1]` + `[Sha26, Cor. 1.8]`), Mazur's torsion bound
    (`t ≤ 16`), the period lower bound (`Ω_E > c_Ω H_E^{-1/12}`), and Pillar B (`L ≤ exp B_0`). -/
theorem tier1_rank0_sha_assembly
    {sha Ω_E cProd L B0 H_E cΩ : ℝ} {t : ℕ}
    (hsha : 0 < sha) (hΩpos : 0 < Ω_E) (hcProd : 1 ≤ cProd) (hH : 0 < H_E) (hcΩ : 0 < cΩ)
    (ht_pos : 0 < t) (ht : t ≤ 16)
    (hBSD : L = Ω_E * sha * cProd / ((t : ℝ) ^ 2))
    (hL : L ≤ Real.exp B0)
    (hPeriod : cΩ * H_E ^ (-(1 / 12 : ℝ)) < Ω_E) :
    sha < (256 / cΩ) / cProd * H_E ^ (1 / 12 : ℝ) * Real.exp B0 := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have ht2_pos : (0 : ℝ) < (t : ℝ) ^ 2 := sq_pos_of_pos htR
  have ht2 : (t : ℝ) ^ 2 ≤ 256 := by
    have : (t : ℝ) ≤ 16 := by exact_mod_cast ht
    nlinarith
  have h1 : Ω_E * sha * cProd = L * (t : ℝ) ^ 2 := by
    rw [hBSD]; field_simp
  have h2 : L * (t : ℝ) ^ 2 ≤ 256 * Real.exp B0 := by
    have hLnn : 0 ≤ L := by
      rw [hBSD]; positivity
    nlinarith [Real.exp_pos B0]
  have hrec := period_reciprocal_upper_bound hH hcΩ hPeriod
  have hcpos : 0 < cProd := by linarith
  have hexp_pos : 0 < Real.exp B0 := Real.exp_pos B0
  have h3 : sha ≤ 256 / Ω_E / cProd * Real.exp B0 := by
    have hstep : sha * (Ω_E * cProd) ≤ 256 * Real.exp B0 := by linarith
    calc sha = sha * (Ω_E * cProd) / (Ω_E * cProd) := by field_simp
      _ ≤ (256 * Real.exp B0) / (Ω_E * cProd) :=
          div_le_div_of_nonneg_right hstep (by positivity)
      _ = 256 / Ω_E / cProd * Real.exp B0 := by ring
  have hstrict : 256 / Ω_E / cProd * Real.exp B0 <
      (256 / cΩ) * H_E ^ (1 / 12 : ℝ) / cProd * Real.exp B0 := by
    apply mul_lt_mul_of_pos_right _ hexp_pos
    exact div_lt_div_of_pos_right hrec hcpos
  have hrew : (256 / cΩ) * H_E ^ (1 / 12 : ℝ) / cProd * Real.exp B0 =
      (256 / cΩ) / cProd * H_E ^ (1 / 12 : ℝ) * Real.exp B0 := by ring
  linarith

/-- Tier 1 (`abc`-free) conditional assembly in rank 1:
    bounds BOTH `sha * Reg` AND standalone `Reg` (using `sha ≥ 1`). -/
theorem tier1_rank1_sha_reg_assembly
    {sha Reg Ω_E cProd Lprime B1 H_E cΩ : ℝ} {t : ℕ}
    (hsha : 1 ≤ sha) (hReg : 0 < Reg) (hΩpos : 0 < Ω_E) (hcProd : 1 ≤ cProd)
    (hH : 0 < H_E) (hcΩ : 0 < cΩ) (ht_pos : 0 < t) (ht : t ≤ 16)
    (hBSD : Lprime = Ω_E * Reg * sha * cProd / ((t : ℝ) ^ 2))
    (hL : Lprime ≤ Real.exp B1)
    (hPeriod : cΩ * H_E ^ (-(1 / 12 : ℝ)) < Ω_E) :
    sha * Reg < (256 / cΩ) / cProd * H_E ^ (1 / 12 : ℝ) * Real.exp B1 ∧
    Reg < (256 / cΩ) / cProd * H_E ^ (1 / 12 : ℝ) * Real.exp B1 := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have ht2_pos : (0 : ℝ) < (t : ℝ) ^ 2 := sq_pos_of_pos htR
  have ht2 : (t : ℝ) ^ 2 ≤ 256 := by
    have : (t : ℝ) ≤ 16 := by exact_mod_cast ht
    nlinarith
  have h1 : Ω_E * (sha * Reg) * cProd = Lprime * (t : ℝ) ^ 2 := by
    rw [hBSD]; field_simp
  have hLnn : 0 ≤ Lprime := by rw [hBSD]; positivity
  have h2 : Lprime * (t : ℝ) ^ 2 ≤ 256 * Real.exp B1 := by nlinarith [Real.exp_pos B1]
  have hrec := period_reciprocal_upper_bound hH hcΩ hPeriod
  have hcpos : 0 < cProd := by linarith
  have hexp_pos : 0 < Real.exp B1 := Real.exp_pos B1
  have h3 : sha * Reg ≤ 256 / Ω_E / cProd * Real.exp B1 := by
    have hstep : (sha * Reg) * (Ω_E * cProd) ≤ 256 * Real.exp B1 := by linarith
    calc sha * Reg = (sha * Reg) * (Ω_E * cProd) / (Ω_E * cProd) := by field_simp
      _ ≤ (256 * Real.exp B1) / (Ω_E * cProd) :=
          div_le_div_of_nonneg_right hstep (by positivity)
      _ = 256 / Ω_E / cProd * Real.exp B1 := by ring
  have hstrict : 256 / Ω_E / cProd * Real.exp B1 <
      (256 / cΩ) / cProd * H_E ^ (1 / 12 : ℝ) * Real.exp B1 := by
    have h4 : 256 / Ω_E / cProd * Real.exp B1 <
        (256 / cΩ) * H_E ^ (1 / 12 : ℝ) / cProd * Real.exp B1 :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hrec hcpos) hexp_pos
    have hrew : (256 / cΩ) * H_E ^ (1 / 12 : ℝ) / cProd * Real.exp B1 =
        (256 / cΩ) / cProd * H_E ^ (1 / 12 : ℝ) * Real.exp B1 := by ring
    linarith
  have hprod : sha * Reg < (256 / cΩ) / cProd * H_E ^ (1 / 12 : ℝ) * Real.exp B1 :=
    lt_of_le_of_lt h3 hstrict
  have hReg_le : Reg ≤ sha * Reg := by nlinarith
  exact ⟨hprod, lt_of_le_of_lt hReg_le hprod⟩

/-- Tier 2 (`abc`-free) standalone `#Sha` upper bound in rank 1 via Petsche (2006, Theorem 2)
    for `d = 1`: with `Reg = 2 h_Silv(P_0) ≥ 2 c_P(σ) log|Δ_E|`, dividing Tier 1 by `Reg`
    yields an explicit tower-free upper bound on `#Sha(E/ℚ)`. -/
theorem tier2_rank1_sha_petsche_assembly
    {sha Reg logDelta σ U : ℝ}
    (hsha : 0 < sha) (hσ : 1 ≤ σ) (hlogD : 0 < logDelta)
    (hTier1 : sha * Reg < U)
    (hPetsche : (2 * logDelta) / (10 ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2) ≤ Reg) :
    sha < (5 * 10 ^ 14 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2 / logDelta) * U := by
  have harg : 1 < 104613 * σ ^ 2 := by nlinarith
  have hlog_pos : 0 < Real.log (104613 * σ ^ 2) := Real.log_pos harg
  have hden_pos : 0 < (10 : ℝ) ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2 := by positivity
  have hlb_pos : 0 < (2 * logDelta) / (10 ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2) :=
    div_pos (by linarith) hden_pos
  have hstep : sha * ((2 * logDelta) / (10 ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2)) < U :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hPetsche hsha.le) hTier1
  have hinv : ((2 * logDelta) / (10 ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2))⁻¹ =
      5 * 10 ^ 14 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2 / logDelta := by
    field_simp
    ring
  calc sha = sha * ((2 * logDelta) / (10 ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2)) *
        ((2 * logDelta) / (10 ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hlb_pos.ne', mul_one]
    _ < U * ((2 * logDelta) / (10 ^ 15 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2))⁻¹ :=
        mul_lt_mul_of_pos_right hstep (inv_pos.mpr hlb_pos)
    _ = (5 * 10 ^ 14 * σ ^ 6 * (Real.log (104613 * σ ^ 2)) ^ 2 / logDelta) * U := by
        rw [hinv, mul_comm]

/-- Tier 3 Goldfeld–Szpiro exponent assembly: combining `H_E ≤ K_1 N_E^{6 + 6 ε}` (from `[OAI-abc]`),
    `exp(B_r(N_E)) ≤ K_2 N_E^{ε / 2}` (from Pillar B), and `Reg_E ≥ c_reg` (from Petsche + bounded `σ_E`),
    we obtain `#Sha ≤ C N_E^{1/2 + ε}`. -/
theorem tier3_goldfeld_szpiro_assembly
    {sha H_E N_E B_r K1 K2 c_pref ε : ℝ}
    (hH : 0 < H_E) (hN : 0 < N_E) (hK1 : 0 < K1) (hc : 0 < c_pref)
    (hTier : sha < c_pref * H_E ^ (1 / 12 : ℝ) * Real.exp B_r)
    (hHeight : H_E ≤ K1 * N_E ^ (6 + 6 * ε))
    (hSubexp : Real.exp B_r ≤ K2 * N_E ^ (ε / 2)) :
    sha < (c_pref * K1 ^ (1 / 12 : ℝ) * K2) * N_E ^ (1 / 2 + ε) := by
  have hH12 : H_E ^ (1 / 12 : ℝ) ≤ K1 ^ (1 / 12 : ℝ) * N_E ^ ((1 / 2 : ℝ) + ε / 2) := by
    have h1 := Real.rpow_le_rpow hH.le hHeight (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rw [Real.mul_rpow hK1.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le] at h1
    have hexp : (6 + 6 * ε) * (1 / 12 : ℝ) = 1 / 2 + ε / 2 := by ring
    rw [hexp] at h1
    exact h1
  have hNcomb : N_E ^ ((1 / 2 : ℝ) + ε / 2) * N_E ^ (ε / 2) = N_E ^ (1 / 2 + ε) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  calc sha < c_pref * H_E ^ (1 / 12 : ℝ) * Real.exp B_r := hTier
    _ ≤ c_pref * (K1 ^ (1 / 12 : ℝ) * N_E ^ ((1 / 2 : ℝ) + ε / 2)) * (K2 * N_E ^ (ε / 2)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hH12 hc.le
        · exact hSubexp
        · exact (Real.exp_pos B_r).le
        · positivity
    _ = (c_pref * K1 ^ (1 / 12 : ℝ) * K2) * (N_E ^ ((1 / 2 : ℝ) + ε / 2) * N_E ^ (ε / 2)) := by
        ring
    _ = (c_pref * K1 ^ (1 / 12 : ℝ) * K2) * N_E ^ (1 / 2 + ε) := by rw [hNcomb]

end ExplicitMordellWeilGoldfeldSzpiro
