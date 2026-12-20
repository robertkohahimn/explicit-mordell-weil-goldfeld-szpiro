# Explicit Brumer–Mestre–Bober Mordell–Weil Rank Bounds, High-Rank Conductor Lower Bounds, and Explicit Goldfeld–Szpiro Bounds in Ranks 0 and 1

**Author:** Minh Khoa Pham (Independent researcher)  
**License:** CC BY 4.0

## Overview

This repository contains the manuscript, 55-digit pure standard-library Python certification suite, and Lean 4 formalization for Paper IX, establishing explicit analytic and arithmetic bounds for elliptic curves $E/\mathbb{Q}$ with every conditional dependency cleanly separated by theorem:

1. **Pillar A — Explicit Mordell–Weil Rank & Conductor Lower Bounds** *(conditional on `[RH26, Thm. 1.1]` + `[BSD26, Thm. 1.1]`, strictly `abc`-free)*:
   - **Universal Fejér-kernel rank bound (Theorem 1.1):** For every $E/\mathbb{Q}$ of conductor $N_E$ and every $T > 0$,
     $$\operatorname{rank} E(\mathbb{Q}) < \frac{\log N_E}{T} + \frac{16.25984\,e^{T/2}}{T^2} + 1 + \frac{1.013}{T},$$
     yielding $\operatorname{rank} E(\mathbb{Q}) \le (\frac{1}{2} + o(1))\frac{\log N_E}{\log\log N_E}$ with explicit finite-$N_E$ constants (e.g., $\operatorname{rank} E(\mathbb{Q}) \le 14$ for $N_E \le 10^{12}$ and $\le 55$ at Elkies's conductor $3.5 \times 10^{141}$).
   - **Certified conductor lower bounds $N_{\min}(r)$ for $r = 0, 1, \dots, 28$ (Theorem 1.2):** Using rational 8-term positive-definite cosine convolution kernels $F = (g * \tilde{g})/F(0)$ certified to 55 digits, recovering exact $N_{\min}(0) = 11$ (`11a1`) and exact $N_{\min}(1) = 37$ (`37a1`), and certifying $N_{\min}(2) \ge 223$, $N_{\min}(3) \ge 3{,}028$, $N_{\min}(10) \ge 3.719 \times 10^{16}$, $N_{\min}(20) \ge 2.862 \times 10^{43}$, and $N_{\min}(28) \ge 6.971 \times 10^{68}$.

2. **Pillar B — Explicit Chandee–Soundararajan Bounds on $L(E,1)$ and $L'(E,1)$** *(conditional only on `[RH26, Thm. 1.1]`, strictly `abc`-free)*:
   - **Theorem 1.3:** Passes to the $\sigma \to +\infty$ limit of an elementary minorant to bound both $\log L(E,1)$ ($r = 0$) and $\log L'(E,1)$ ($r = 1$) with leading constant $\frac{\log 2}{2} = 0.3465735902\dots$ in $\frac{\log N_E}{\log\log N_E}$, no $\log\log\log N_E$ loss in the secondary term, negative Gamma constant $C_\Gamma(\Delta) < 0$ for all $\Delta \ge 1$, and exact rank-1 offset $\log(\Delta/2) + C_0$ ($C_0 = 0.2095053618\dots$).

3. **Pillar C — Sharp Real-Period Lower Bound & Explicit Goldfeld–Szpiro Bounds** *(Tiers 1–2 strictly `abc`-free; Tier 3 adds `[OAI-abc]`)*:
   - **Unconditional AGM period bound (Theorem 1.4):** Six-line pure-algebraic proof that $\Omega_E > 2\pi H_E^{-1/12}$ ($\Delta_E < 0$) and $\Omega_E > 4\pi H_E^{-1/12}$ ($\Delta_E > 0$), where $H_E = \max(|c_4|^3, c_6^2)$.
   - **Tier 1 (`abc`-free, Theorem 1.5(a)):** Explicit tower-free bounds on $\#\Sha(E/\mathbb{Q})$ in rank 0, and on $\#\Sha(E/\mathbb{Q}) \cdot \operatorname{Reg}_E$ and $\operatorname{Reg}_E$ in rank 1.
   - **Tier 2 (`abc`-free, Theorem 1.5(b)):** Standalone explicit bound on $\#\Sha(E/\mathbb{Q})$ in rank 1 via Petsche (2006, Theorem 2) with exact normalization $\operatorname{Reg}_E = 2\widehat{h}_{\mathrm{Silv}}(P_0)$.
   - **Tier 3 (adds `[OAI-abc]`, Theorem 1.5(c)):** Goldfeld–Szpiro conjecture $\#\Sha(E/\mathbb{Q}) \ll_\varepsilon N_E^{1/2+\varepsilon}$ (ranks 0 and 1) and $\operatorname{Reg}_E \ll_\varepsilon N_E^{1/2+\varepsilon}$ (rank 1).

## Repository Layout

- `paper/main.tex` — Self-contained pure `pdfLaTeX` (`amsart`) manuscript with inline bibliography.
- `paper/references.bib` — Matching BibTeX database (24 entries, 1-to-1 with `main.tex`).
- `paper/anc/verify_paper9_bounds.py` — Pure standard-library Python verifier (70-digit internal `Decimal` precision, 55-digit certified outputs, zero external dependencies).
- `paper/anc/cutoffs_paper9.json` — All 55-digit certified constants, benchmark tables, and 29 rational 8-term cosine kernels ($r = 0, \dots, 28$).
- `lean/ExplicitMordellWeilGoldfeldSzpiro.lean` — Lean 4 / Mathlib (`v4.33.1`) formalization (41 proved theorems and lemmas, 4 definitions, zero `sorry`, zero warnings, zero `native_decide`, standard axioms only).
- `lean/README.md` — Summary and verification instructions for the Lean 4 formalization.

## Reproducing All Verifications

### 1. Python 55-Digit Certification (Zero External Dependencies)
```bash
python3 paper/anc/verify_paper9_bounds.py
```
Independently recomputes all constants, all 29 conductor certificates, Pillar B benchmarks, curve checks (`11a1`, `37a1`, `389a1`, `5077a1`), Petsche constants, and local valuation lemmas, asserting an exact 55-digit full JSON match with `paper/anc/cutoffs_paper9.json` (~90 s, exit code 0).

### 2. Lean 4 Formal Verification
```bash
cd /Users/zanyk/Projects/open-math-agents/.oma/formal-conjectures && \
  /Users/zanyk/.elan/bin/lake env lean \
  /Users/zanyk/Projects/explicit-mordell-weil-goldfeld-szpiro/lean/ExplicitMordellWeilGoldfeldSzpiro.lean
```
Expected: exit code `0` with empty output.
