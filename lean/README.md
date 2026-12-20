# Lean 4 Formalization (Paper IX)

File: `ExplicitMordellWeilGoldfeldSzpiro.lean`  
Toolchain: Lean 4 + Mathlib (`v4.33.1`)

## Contents (41 Proved Theorems & Lemmas, 4 Definitions)

Definitions: `fejerKernel` ($F_T(x) = \max(1 - |x|/T, 0)$), `fejerHat` ($\widehat{F}_T(t) = 4\sin^2(Tt/2)/(Tt^2)$), `cosineRawNorm` ($F_0 = (T/2)\sum c_k^2$), `cosineHatZero` ($\widehat{F}(0) = \frac{8T}{\pi^2} (\sum (-1)^k c_k/(2k+1))^2 / \sum c_k^2$).

- **Section 1 — Pillar A: Positive-Definite Kernels & Weil Rank Bounds (16):** `fejerKernel_nonneg`, `fejerKernel_even`, `fejerKernel_at_zero`, `fejerKernel_le_one`, `fejerKernel_one_sub_le`, `fejerHat_at_zero`, `fejerHat_nonneg`, `cosineRawNorm_pos`, `conv_hat_nonneg`, `cosineHatZero_nonneg`, `prime_sq_good_bound`, `prime_sq_bad_bound`, `fejer_gamma_ibp_cancel`, `weil_rank_and_conductor_assembly`, `universal_fejer_rank_assembly`, `conductor_nat_lower_bound`.
- **Section 2 — Pillar B: Chandee–Soundararajan Minorant & $L^{(r)}(E, 1)$ Bounds (8):** `cs_minorant_integrand_bounds`, `cs_sinh_div_cosh_sq_lt`, `cs_kernel_linear_bound_step`, `cs_two_x_G_min_bound`, `cs_phi_deriv_numerator_le_two`, `cs_C_gamma_neg`, `cs_k1_boundary_cancel`, `pillar_B_log_L_bound_assembly`.
- **Section 3 — Pillar C: Pure-Algebraic AGM Real-Period Lower Bound (9):** `depressed_cubic_pos_of_ge_sixth`, `largest_root_lt_sixth`, `root_gt_neg_sixth`, `am_sq_le_rms_sq`, `period_pos_disc_bound`, `period_neg_disc_Q_small`, `period_neg_disc_Q_large`, `period_neg_disc_bound`, `period_reciprocal_upper_bound`.
- **Section 4 — Pillar C: Additive-Prime Valuation Lemmas & Tiers 1–3 Assemblies (8):** `additive_prime_val_bound_ge5`, `additive_prime_val_bound_p2`, `additive_prime_val_bound_p3`, `abc_height_exponent_reduction`, `tier1_rank0_sha_assembly`, `tier1_rank1_sha_reg_assembly`, `tier2_rank1_sha_petsche_assembly`, `tier3_goldfeld_szpiro_assembly`.

## What Is Proved

- **Pillar A.** Nonnegativity of $\widehat{F}_T(t)$ and cosine-convolution transforms $\widehat{F}(t) = |\widehat{g}(t)|^2 / F_0 \ge 0$, worst-case prime-square bounds at good and bad primes, exact cancellation $\frac{\pi^2}{3T} - \frac{16 c_\theta}{T} < 0$ ($c_\theta = 1.01624$), conditional assembly of the universal Fejér rank bound and conductor lower bounds from `[RH26, Thm. 1.1]` + `[BSD26, Thm. 1.1]`, and integer-ceiling deduction $M + 1 \le N$.
- **Pillar B.** Pointwise Chandee–Soundararajan minorant bounds ($0 \le m_{\sigma,\Delta}'(u) \le \frac{u}{u^2+t^2}$), the 1-line bound $\sinh(2aw)/\cosh^2 w < 2 e^{-2(1-a)w}$, the 2-line algebraic step $(1-a)H(a) \le (2\log 2)a$, the two-sided kernel bound $0 \le 2x G_{\infty,\Delta}(x) \le \min(1, (2\log 2)(1 - x/\Delta))$, the integrand bound $(2+t)t^{1-a} - t^a \le 2$, negativity $C_\Gamma(\Delta) < 0$ for all $\Delta \ge 1$, and conditional assembly for both $r = 0$ and $r = 1$.
- **Pillar C (Period Bound).** Complete pure-algebraic proof that $-\frac{1}{6} < e_1 < \frac{1}{6}$ for the depressed cubic $4u^3 - \frac{a}{12}u - \frac{b}{216}$ ($|a|, |b| \le 1$, $a^3 \ne b^2$), giving $\Omega_E > 4\pi H_E^{-1/12}$ when $\Delta_E > 0$ and $\Omega_E > 2\pi H_E^{-1/12}$ when $\Delta_E < 0$, plus $256/\Omega_E < \eta_E H_E^{1/12}$.
- **Pillar C (Valuations & Goldfeld–Szpiro).** Local minimality valuation bounds $\min(3u, 2w) \le u + w + 1$ ($p \ge 5$) and $\le u + w + 3$ ($p = 2, 3$) by `omega`, algebraic exponent reduction from `[OAI-abc]` to $H_E \ll_\varepsilon N_E^{6+\varepsilon}$, and end-to-end conditional assemblies for Tier 1 (`abc`-free $\#\Sha$ in rank 0, $\#\Sha \cdot \operatorname{Reg}_E$ and $\operatorname{Reg}_E$ in rank 1), Tier 2 (`abc`-free standalone $\#\Sha$ in rank 1 via Petsche 2006 Theorem 2 with $\operatorname{Reg}_E = 2\widehat{h}_{\mathrm{Silv}}(P_0)$), and Tier 3 (Goldfeld–Szpiro $\#\Sha \ll_\varepsilon N_E^{1/2+\varepsilon}$).

## Verification

Compiled with zero `sorry`, zero warnings, zero `native_decide`, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
cd /Users/zanyk/Projects/open-math-agents/.oma/formal-conjectures && \
  /Users/zanyk/.elan/bin/lake env lean \
  /Users/zanyk/Projects/explicit-mordell-weil-goldfeld-szpiro/lean/ExplicitMordellWeilGoldfeldSzpiro.lean
```

Expected: exit code `0` with empty output.
