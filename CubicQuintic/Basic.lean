/-
Copyright (c) 2026 Alvaro H. Salas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvaro H. Salas
-/
import Mathlib

/-!
# The cubic–quintic Duffing oscillator: basic definitions

We study the initial-value problem
`x'' + α x + β x³ + γ x⁵ = 0`, `x(0) = x₀`, `x'(0) = v₀`, and write `s = x₀²`.

This file fixes the notation of A. H. Salas, *Exact solutions and dynamics of cubic and
cubic–quintic Duffing oscillators: discriminant-based real reductions, radical
parametrization and periods* (submitted to ZAMM, 2026):

* `C1`      – the energy constant `C₁ = v₀²/2 + V(x₀)`, eq. (26);
* `P`       – the energy polynomial `P(z) = 2C₁ − αz − βz²/2 − γz³/3`, so that `x'² = P(x²)`;
* `discCQ`  – the cubic–quintic discriminant `Δ`, eq. (33);
* `energyCubic` – `P` as a Mathlib `Cubic`, so that `Δ` can be compared with `Cubic.discr`;
* `F`       – the parameter cubic of the branch `μ = 0`, eq. (31);
* `fEq`, `gEq`, `H` – the weighted equations (38)–(39) and the eliminant (41) of the branch `μ ≠ 0`.

An interactive step-by-step implementation is available at <https://fizmako.com/zammcq>.
-/

noncomputable section

namespace CubicQuintic

/-- The energy constant `C₁ = v₀²/2 + α s/2 + β s²/4 + γ s³/6`, where `s = x₀²` (eq. (26)). -/
def C1 (α β γ s v₀ : ℝ) : ℝ := v₀ ^ 2 / 2 + α * s / 2 + β * s ^ 2 / 4 + γ * s ^ 3 / 6

/-- The energy polynomial `P(z) = 2C₁ − αz − βz²/2 − γz³/3`; along solutions `x'² = P(x²)`. -/
def P (α β γ C₁ z : ℝ) : ℝ := 2 * C₁ - α * z - β / 2 * z ^ 2 - γ / 3 * z ^ 3

/-- The cubic–quintic discriminant `Δ` of eq. (33). -/
def discCQ (α β γ C₁ : ℝ) : ℝ :=
  α ^ 2 * β ^ 2 / 4 - 4 * α ^ 3 * γ / 3 + C₁ * β ^ 3 - 6 * C₁ * α * β * γ - 12 * C₁ ^ 2 * γ ^ 2

/-- The energy polynomial as a Mathlib `Cubic`: `(−γ/3) z³ + (−β/2) z² + (−α) z + 2C₁`. -/
def energyCubic (α β γ C₁ : ℝ) : Cubic ℝ := ⟨-γ / 3, -β / 2, -α, 2 * C₁⟩

/-- The parameter cubic `F(λ)` of the branch `μ = 0` (eq. (31)). -/
def F (α β γ s v₀ lam : ℝ) : ℝ :=
  6 * v₀ ^ 2 * lam ^ 3 - 6 * (α + β * s + γ * s ^ 2) * lam ^ 2 - 3 * (β + 2 * γ * s) * lam - 2 * γ

/-- The first weighted parameter equation `f(L, M) = 0` (eq. (38)), with `L = λ/h`, `M = μ/h²`. -/
def fEq (α β C₁ L M : ℝ) : ℝ := β + 4 * α * L - 12 * C₁ * L ^ 2 - 16 * C₁ * M

/-- The second weighted parameter equation `g(L, M) = 0` (eq. (39)). -/
def gEq (α β γ C₁ L M : ℝ) : ℝ :=
  2 * γ + 3 * β * L + 6 * α * L ^ 2 + 24 * α * M - 12 * C₁ * L ^ 3 - 144 * C₁ * L * M

/-- The eliminant cubic `H(L)` of eq. (41). -/
def H (α β γ C₁ L : ℝ) : ℝ :=
  192 * C₁ ^ 2 * L ^ 3 - 96 * C₁ * α * L ^ 2 + 12 * (α ^ 2 - C₁ * β) * L + 3 * α * β + 4 * C₁ * γ

end CubicQuintic

end
