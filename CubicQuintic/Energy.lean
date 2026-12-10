/-
Copyright (c) 2026 Alvaro H. Salas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvaro H. Salas
-/
import CubicQuintic.Basic

/-!
# Energy of the cubic–quintic oscillator

* `energy_hasDerivAt_zero`: the energy `v² + αu² + βu⁴/2 + γu⁶/3` is conserved along solutions
  of `u' = v`, `v' = −(αu + βu³ + γu⁵)`;
* `energy_factor`: the difference of energies between two displacements factors through
  `A² − x²`, the algebraic origin of the turning points;
* `quartic_reduction`: the substitution `w = x²` turns the energy into a quartic first integral.
-/

namespace CubicQuintic

/-- Energy conservation: along any solution of `u' = v`, `v' = −(αu + βu³ + γu⁵)`, the derivative
of `v² + α u² + β u⁴ / 2 + γ u⁶ / 3` vanishes. -/
theorem energy_hasDerivAt_zero (u v : ℝ → ℝ) (α β γ t : ℝ)
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (-(α * u t + β * (u t) ^ 3 + γ * (u t) ^ 5)) t) :
    HasDerivAt (fun s => (v s) ^ 2 + α * (u s) ^ 2 + β / 2 * (u s) ^ 4 + γ / 3 * (u s) ^ 6) 0 t := by
  have h1 := hv.fun_pow 2
  have h2 := (hu.fun_pow 2).const_mul α
  have h3 := (hu.fun_pow 4).const_mul (β / 2)
  have h4 := (hu.fun_pow 6).const_mul (γ / 3)
  have h := ((h1.add h2).add h3).add h4
  convert h using 1
  norm_num
  ring

/-- The energy difference between amplitude `A` and displacement `x` is divisible by `A² − x²`. -/
theorem energy_factor (α β γ A x : ℝ) :
    α * (A ^ 2 - x ^ 2) + β / 2 * (A ^ 4 - x ^ 4) + γ / 3 * (A ^ 6 - x ^ 6) =
      (A ^ 2 - x ^ 2) * (α + β / 2 * (A ^ 2 + x ^ 2) + γ / 3 * (A ^ 4 + A ^ 2 * x ^ 2 + x ^ 4)) := by
  ring

/-- With `w = x²` (so `w' = 2 x v`), the energy identity becomes a quartic first integral for `w`. -/
theorem quartic_reduction (α β γ C x v : ℝ)
    (h : v ^ 2 + α * x ^ 2 + β / 2 * x ^ 4 + γ / 3 * x ^ 6 = C) :
    (2 * x * v) ^ 2 = 4 * C * x ^ 2 - 4 * α * x ^ 4 - 2 * β * x ^ 6 - 4 * γ / 3 * x ^ 8 := by
  linear_combination 4 * x ^ 2 * h

/-- Along a solution, `x'² = P(x²)`: the energy identity in terms of the energy polynomial. -/
theorem velocity_sq_eq_P (α β γ C₁ x v : ℝ)
    (h : v ^ 2 / 2 + α * x ^ 2 / 2 + β * x ^ 4 / 4 + γ * x ^ 6 / 6 = C₁) :
    v ^ 2 = P α β γ C₁ (x ^ 2) := by
  unfold P
  linear_combination 2 * h

end CubicQuintic
