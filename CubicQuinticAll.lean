/-
CubicQuinticLean — all files in one, for https://live.lean-lang.org
(paste the whole file; it is generated from CubicQuintic/*.lean by scripts/make_single_file.py)
-/
import Mathlib


-- ===== CubicQuintic/Basic.lean =====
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


-- ===== CubicQuintic/Energy.lean =====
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


-- ===== CubicQuintic/Weierstrass.lean =====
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


-- ===== CubicQuintic/Discriminant.lean =====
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


-- ===== CubicQuintic/RationalChart.lean =====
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


-- ===== CubicQuintic/CubicDuffing.lean =====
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
