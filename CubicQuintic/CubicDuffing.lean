/-
Copyright (c) 2026 Alvaro H. Salas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvaro H. Salas
-/
import CubicQuintic.Basic

/-!
# The cubic Duffing equation with negative discriminant

For `y'' + py + qy³ = 0` with discriminant `D < 0`, the fractional-linear substitution
`y = A (1 − u)/(1 + u)` with `A⁴ = (p² − D)/q²` produces a new cubic Duffing equation for `u` whose
discriminant is positive (Section 2.2 of the paper).

* `fractional_linear_energy`: the transformed first integral (eq. (9));
* `fractional_linear_disc`: `D_u = p_u² − q_u² = 2S(S + p)` with `S = √(p² − D)` (eqs. (13)–(15));
* `fractional_linear_disc_pos`: `D_u > 0`, because `S > |p|`.
-/

namespace CubicQuintic

/-- Eq. (9): with `A₀ = −qA⁴/2` (which equals `(D − p²)/(2q)` when `A⁴ = (p² − D)/q²`), the
odd powers of `u` cancel and the transformed energy is again even and quartic in `u`. -/
theorem fractional_linear_energy (p q A u : ℝ) :
    (-q * A ^ 4 / 2) * (1 + u) ^ 4 - p * A ^ 2 * (1 - u ^ 2) ^ 2 - q * A ^ 4 / 2 * (1 - u) ^ 4 =
      4 * A ^ 2 * (-(p + q * A ^ 2) / 4 + (p - 3 * q * A ^ 2) / 2 * u ^ 2
        - (p + q * A ^ 2) / 4 * u ^ 4) := by
  ring

/-- Eqs. (13)–(15): with `qA² = −S`, the auxiliary discriminant is `p_u² − q_u² = 2S(S + p)`. -/
theorem fractional_linear_disc (p q A S : ℝ) (hA : q * A ^ 2 + S = 0) :
    ((3 * q * A ^ 2 - p) / 2) ^ 2 - ((p + q * A ^ 2) / 2) ^ 2 = 2 * S * (S + p) := by
  linear_combination (-2 * (-A ^ 2 * q + S + p)) * hA

/-- The auxiliary discriminant is positive: `S = √(p² − D) > |p|` when `D < 0`. -/
theorem fractional_linear_disc_pos (p S : ℝ) (hS : |p| < S) : 0 < 2 * S * (S + p) := by
  have h := abs_lt.mp hS
  have h0 : 0 < S := lt_of_le_of_lt (abs_nonneg p) hS
  have hSp : 0 < S + p := by linarith [h.1]
  nlinarith [mul_pos h0 hSp]

end CubicQuintic
