/-
Copyright (c) 2026 Alvaro H. Salas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvaro H. Salas
-/
import CubicQuintic.Basic

/-!
# Weierstrass form of the quartic first integral

The shift `w ↦ w + α/3` removes the quadratic term of the cubic in the quartic first integral,
which brings it to the Weierstrass normal form `4w³ − g₂ w − g₃` with the invariants below.
-/

noncomputable section

namespace CubicQuintic

/-- The Weierstrass invariant `g₂`. -/
def g2 (α β C : ℝ) : ℝ := 4 * α ^ 2 / 3 + 2 * β * C

/-- The Weierstrass invariant `g₃`. -/
def g3 (α β γ C : ℝ) : ℝ := 8 * α ^ 3 / 27 + 2 * α * β * C / 3 + 4 * γ * C ^ 2 / 3

/-- Reduction to Weierstrass normal form. -/
theorem weierstrass_reduction (α β γ C w : ℝ) :
    4 * (w + α / 3) ^ 3 - 4 * α * (w + α / 3) ^ 2 - 2 * β * C * (w + α / 3) - 4 * γ * C ^ 2 / 3 =
      4 * w ^ 3 - g2 α β C * w - g3 α β γ C := by
  unfold g2 g3
  ring

end CubicQuintic

end
