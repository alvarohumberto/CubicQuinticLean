/-
Copyright (c) 2026 Alvaro H. Salas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvaro H. Salas
-/
import CubicQuintic.Basic

/-!
# One invariant governs every parameter equation

The main algebraic observation of the paper: the energy polynomial `P`, the parameter cubic `F`
of the branch `μ = 0` and the eliminant `H` of the branch `μ ≠ 0` all have discriminants
proportional to the same invariant `Δ`. All discriminants are Mathlib's `Cubic.discr`.

* `disc_energyCubic`: `Disc P = Δ` (eq. (46));
* `disc_F`: `Disc F = 1296 Δ` (eq. (33));
* `disc_H`: `Disc H = 1152² C₁⁴ Δ` (eq. (42));
* `cardano_invariant`: `4K₀³ − J₀² = 108 C₁² Δ` (Section 4);
* `discCQ_turning_point`: at a turning point `Δ = a_s² D₀ / 36` (Section 3.1).
-/

namespace CubicQuintic

/-- The discriminant of the energy polynomial is the cubic–quintic invariant `Δ` (eq. (46)). -/
theorem disc_energyCubic (α β γ C₁ : ℝ) :
    (energyCubic α β γ C₁).discr = discCQ α β γ C₁ := by
  simp only [Cubic.discr, energyCubic, discCQ]
  ring

/-- The parameter cubic `F` of the branch `μ = 0` has discriminant `1296 Δ` (eq. (33)). -/
theorem disc_F (α β γ s v₀ : ℝ) :
    (⟨6 * v₀ ^ 2, -6 * (α + β * s + γ * s ^ 2), -3 * (β + 2 * γ * s), -2 * γ⟩ : Cubic ℝ).discr =
      1296 * discCQ α β γ (C1 α β γ s v₀) := by
  simp only [Cubic.discr, discCQ, C1]
  ring

/-- The eliminant `H` of the branch `μ ≠ 0` has discriminant `1152² C₁⁴ Δ` (eq. (42)). -/
theorem disc_H (α β γ C₁ : ℝ) :
    (⟨192 * C₁ ^ 2, -96 * C₁ * α, 12 * (α ^ 2 - C₁ * β), 3 * α * β + 4 * C₁ * γ⟩ : Cubic ℝ).discr =
      1152 ^ 2 * C₁ ^ 4 * discCQ α β γ C₁ := by
  simp only [Cubic.discr, discCQ]
  ring

/-- The Cardano invariants `K₀ = α² + 3C₁β`, `J₀ = 2α³ + 9C₁αβ + 36C₁²γ` of the depressed form of
`H` satisfy `4K₀³ − J₀² = 108 C₁² Δ`. -/
theorem cardano_invariant (α β γ C₁ : ℝ) :
    4 * (α ^ 2 + 3 * C₁ * β) ^ 3 - (2 * α ^ 3 + 9 * C₁ * α * β + 36 * C₁ ^ 2 * γ) ^ 2 =
      108 * C₁ ^ 2 * discCQ α β γ C₁ := by
  unfold discCQ
  ring

/-- At a turning point (`v₀ = 0`), `Δ = a_s² D₀ / 36` with `a_s = α + βs + γs²` and
`D₀ = 9β² − 48αγ − 12βγs − 12γ²s²`. -/
theorem discCQ_turning_point (α β γ s : ℝ) :
    discCQ α β γ (C1 α β γ s 0) =
      (α + β * s + γ * s ^ 2) ^ 2 *
        (9 * β ^ 2 - 48 * α * γ - 12 * β * γ * s - 12 * γ ^ 2 * s ^ 2) / 36 := by
  unfold discCQ C1
  ring

end CubicQuintic
