/-
Copyright (c) 2026 Alvaro H. Salas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvaro H. Salas
-/
import CubicQuintic.Basic

/-!
# The rational–Jacobi chart and the reduction of the sextic

The ansatz `x = y √(h / (1 + λy² + μy⁴))` reduces the cubic–quintic oscillator to a cubic Duffing
equation for `y`. This file verifies the algebra behind the two parameter branches.

* `rational_chart`: under the parameter equations, the energy of `x` cancels to
  `(1 − μz²)²` times the energy of `y` (eqs. (29), (67));
* `F_eq_homogenized`, `F_eq_zero_of_P_eq_zero`: every root `ρ ≠ s` of `P` gives a root
  `λ = 1/(ρ − s)` of `F` (branch `μ = 0`, eq. (47));
* `H_eq`, `cardano_form`: elimination of `M` and the depressed cubic (Section 4);
* `P_factorization`: the weighted equations are equivalent to the factorization (50) of `P`;
* `normalization_sq`, `P_s_eq`: the identities (54)–(55) for the normalization `h`;
* `normalization_product`: the product of the three normalization discriminants (Theorem 3);
* `turning_point_delta`: `δ₁ = K_a / H_a` at a turning point (eq. (63)).
-/

namespace CubicQuintic

/-- The cancellation behind the rational chart: if the parameter equations hold, the energy of
`x = y √(h/J)` equals `h (1 − μ z²)²` times the auxiliary quadratic energy in `z = y²`. -/
theorem rational_chart (α β γ h C₁ l m z : ℝ)
    (h1 : β * h + 4 * α * l - 12 * C₁ * l ^ 2 - 16 * C₁ * m = 0)
    (h2 : γ * h ^ 2 - 3 * α * l ^ 2 + 12 * C₁ * l ^ 3 - 48 * C₁ * l * m + 12 * α * m = 0) :
    2 * C₁ * h * (1 + l * z + m * z ^ 2) ^ 3 - α * h * z * (1 + l * z + m * z ^ 2) ^ 2
        - β * h ^ 2 * z ^ 2 * (1 + l * z + m * z ^ 2) / 2 - γ * h ^ 3 * z ^ 3 / 3 =
      h * (1 - m * z ^ 2) ^ 2 * (2 * C₁ - (α - 6 * C₁ * l) * z + 2 * C₁ * m * z ^ 2) := by
  linear_combination (-h * z ^ 2 * (1 + l * z + m * z ^ 2) / 2) * h1 + (-h * z ^ 3 / 3) * h2

/-- `F(λ) = 6 λ³ P(s + 1/λ)`, written without division (eq. (47)). -/
theorem F_eq_homogenized (α β γ s v₀ lam : ℝ) :
    F α β γ s v₀ lam =
      6 * (2 * C1 α β γ s v₀ * lam ^ 3 - α * lam ^ 2 * (lam * s + 1)
        - β / 2 * lam * (lam * s + 1) ^ 2 - γ / 3 * (lam * s + 1) ^ 3) := by
  unfold F C1
  ring

/-- Branch `μ = 0`: every root `ρ` of the energy polynomial with `ρ ≠ s` gives the root
`λ = 1/(ρ − s)` of the parameter cubic `F` (stated as `λ (ρ − s) = 1`). -/
theorem F_eq_zero_of_P_eq_zero (α β γ s v₀ ρ lam : ℝ)
    (hP : P α β γ (C1 α β γ s v₀) ρ = 0) (hl : lam * (ρ - s) = 1) :
    F α β γ s v₀ lam = 0 := by
  unfold P C1 at hP
  unfold F
  linear_combination (6 * lam ^ 3) * hP
    + (6 * α * lam ^ 2 + 3 * β * lam ^ 2 * ρ + 3 * β * lam ^ 2 * s + 3 * β * lam
      + 2 * γ * lam ^ 2 * ρ ^ 2 + 2 * γ * lam ^ 2 * ρ * s + 2 * γ * lam ^ 2 * s ^ 2
      + 2 * γ * lam * ρ + 4 * γ * lam * s + 2 * γ) * hl

/-- Elimination of `M`: `H = (3α − 18C₁L) f + 2C₁ g` (eq. (41)). -/
theorem H_eq (α β γ C₁ L M : ℝ) :
    H α β γ C₁ L = (3 * α - 18 * C₁ * L) * fEq α β C₁ L M + 2 * C₁ * gEq α β γ C₁ L M := by
  unfold H fEq gEq
  ring

/-- With `T = 6C₁L − α`, the eliminant becomes the depressed cubic `8T³ − 6K₀T + J₀ = 9C₁H(L)`. -/
theorem cardano_form (α β γ C₁ L : ℝ) :
    8 * (6 * C₁ * L - α) ^ 3 - 6 * (α ^ 2 + 3 * C₁ * β) * (6 * C₁ * L - α)
        + (2 * α ^ 3 + 9 * C₁ * α * β + 36 * C₁ ^ 2 * γ) = 9 * C₁ * H α β γ C₁ L := by
  unfold H
  ring

/-- The weighted parameter equations give the factorization (50) of the energy polynomial. -/
theorem P_factorization (α β γ C₁ L M z : ℝ)
    (hf : fEq α β C₁ L M = 0) (hg : gEq α β γ C₁ L M = 0) :
    P α β γ C₁ z = (2 * C₁ + (4 * C₁ * L - α) * z) * (1 - 2 * L * z + (L ^ 2 - 4 * M) * z ^ 2) := by
  unfold fEq at hf
  unfold gEq at hg
  unfold P
  linear_combination (-(z ^ 2 / 2 - L * z ^ 3 / 2)) * hf - z ^ 3 / 6 * hg

/-- Identity (54): on any root `h` of the normalization quadratic `Ms²h² + (Ls − 1)h + 1 = 0`,
`(1 − μs²)² = h² δ_h` with `μ = Mh²` and `δ_h = (1 − Ls)² − 4Ms²`. -/
theorem normalization_sq (L M s h : ℝ) (hq : M * s ^ 2 * h ^ 2 + (L * s - 1) * h + 1 = 0) :
    (1 - M * h ^ 2 * s ^ 2) ^ 2 = h ^ 2 * ((1 - L * s) ^ 2 - 4 * M * s ^ 2) := by
  linear_combination (-L * h * s + M * h ^ 2 * s ^ 2 + h + 1) * hq

/-- Identity (55): `P(s) = v₀² = [2C₁ + (4C₁L − α)s] δ_h`. -/
theorem P_s_eq (α β γ C₁ L M s : ℝ) (hf : fEq α β C₁ L M = 0) (hg : gEq α β γ C₁ L M = 0) :
    P α β γ C₁ s = (2 * C₁ + (4 * C₁ * L - α) * s) * ((1 - L * s) ^ 2 - 4 * M * s ^ 2) := by
  rw [P_factorization α β γ C₁ L M s hf hg]
  ring

/-- Theorem 3 (product of the normalization discriminants). If `P(z) = 2C₁ ∏ (1 − rᵢ z)`
(with `rᵢ = 1/ρᵢ`), the three discriminants `δᵢ = (1 − s rⱼ)(1 − s rₖ)` satisfy
`4C₁² δ₁δ₂δ₃ = P(s)² = v₀⁴`. -/
theorem normalization_product (C₁ s r₁ r₂ r₃ : ℝ) :
    4 * C₁ ^ 2 * (((1 - s * r₂) * (1 - s * r₃)) * ((1 - s * r₁) * (1 - s * r₃)) *
        ((1 - s * r₁) * (1 - s * r₂))) =
      (2 * C₁ * (1 - s * r₁) * (1 - s * r₂) * (1 - s * r₃)) ^ 2 := by
  ring

/-- Eq. (63) at a turning point `x₀ = a`, written without division: if `12 H_a L₁ = −(3β + 2γa²)`
and `576 H_a² M₁ = D₀`, then `H_a² δ₁ = H_a K_a`, so `δ₁ = K_a / H_a` when `H_a ≠ 0`. Here
`H_a = α + βa²/2 + γa⁴/3`, `K_a = α + βa² + γa⁴` and `D₀ = (3β + 2γa²)² − 48γH_a`. -/
theorem turning_point_delta (α β γ a L₁ M₁ : ℝ)
    (hL : 12 * (α + β / 2 * a ^ 2 + γ / 3 * a ^ 4) * L₁ + (3 * β + 2 * γ * a ^ 2) = 0)
    (hM : 576 * (α + β / 2 * a ^ 2 + γ / 3 * a ^ 4) ^ 2 * M₁
        - ((3 * β + 2 * γ * a ^ 2) ^ 2 - 48 * γ * (α + β / 2 * a ^ 2 + γ / 3 * a ^ 4)) = 0) :
    144 * (α + β / 2 * a ^ 2 + γ / 3 * a ^ 4) ^ 2 * ((1 - L₁ * a ^ 2) ^ 2 - 4 * M₁ * a ^ 4) =
      144 * (α + β / 2 * a ^ 2 + γ / 3 * a ^ 4) * (α + β * a ^ 2 + γ * a ^ 4) := by
  linear_combination
    (a ^ 2 * (4 * L₁ * a ^ 6 * γ + 6 * L₁ * a ^ 4 * β + 12 * L₁ * a ^ 2 * α
      - 10 * a ^ 4 * γ - 15 * a ^ 2 * β - 24 * α)) * hL + (-a ^ 4) * hM

end CubicQuintic
