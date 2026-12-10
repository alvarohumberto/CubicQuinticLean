# CubicQuinticLean

[![Lean build](https://github.com/alvarohumberto/CubicQuinticLean/actions/workflows/build.yml/badge.svg)](https://github.com/alvarohumberto/CubicQuinticLean/actions/workflows/build.yml)
![Lean 4](https://img.shields.io/badge/Lean-4-blue) ![mathlib](https://img.shields.io/badge/mathlib-master-blue) ![sorry-free](https://img.shields.io/badge/sorry-0-brightgreen)

This repository is a machine-checked formalization in **Lean 4 + Mathlib** of the algebraic core of

> A. H. Salas, *Exact solutions and dynamics of cubic and cubic–quintic Duffing oscillators:
> discriminant-based real reductions, radical parametrization and periods* (submitted to ZAMM, 2026).

The paper solves the initial-value problem

$$\ddot x+\alpha x+\beta x^3+\gamma x^5=0,\qquad x(0)=x_0,\quad \dot x(0)=v_0 ,$$

by reducing it to a cubic Duffing equation through the chart $x=y\sqrt{h/(1+\lambda y^2+\mu y^4)}$.
The paper's main algebraic claim is that **one invariant $\Delta$ governs every parameter equation**,
and that the apparent sextic for the chart parameters reduces to a cubic followed by a quadratic.
Both claims are proved here, together with energy conservation and the reductions they rely on.

An interactive step-by-step implementation of the whole procedure is available at **<https://fizmako.com/zammcq>**.

## Main results

Equation numbers refer to the paper. Every theorem is proved without `sorry` and uses only Lean's standard axioms.

| Lean theorem | Statement | Paper |
|---|---|---|
| `disc_energyCubic` | $\operatorname{Disc}P=\Delta$, where $P(z)=2C_1-\alpha z-\tfrac\beta2z^2-\tfrac\gamma3z^3$; uses Mathlib's `Cubic.discr` | (46) |
| `disc_F` | $\operatorname{Disc}F=1296\,\Delta$ for the parameter cubic of the branch $\mu=0$ | (33) |
| `disc_H` | $\operatorname{Disc}H=1152^2C_1^4\,\Delta$ for the eliminant of the branch $\mu\ne0$ | (42) |
| `cardano_invariant` | $4K_0^3-J_0^2=108\,C_1^2\Delta$ | §4 |
| `discCQ_turning_point` | $\Delta=a_s^2D_0/36$ when $v_0=0$ | §3.1 |
| `F_eq_zero_of_P_eq_zero` | $P(\rho)=0,\ \lambda(\rho-s)=1\Rightarrow F(\lambda)=0$: roots of $P$ give the branch $\mu=0$ | (47)–(48) |
| `H_eq`, `cardano_form` | $H=(3\alpha-18C_1L)f+2C_1g$; depressed form $8T^3-6K_0T+J_0=9C_1H$ | (41), (43) |
| `P_factorization` | $f=g=0\Rightarrow P(z)=[2C_1+(4C_1L-\alpha)z][1-2Lz+(L^2-4M)z^2]$ | (50) |
| `normalization_sq`, `P_s_eq` | $(1-\mu s^2)^2=h^2\delta_h$ and $v_0^2=[2C_1+(4C_1L-\alpha)s]\,\delta_h$ | (54)–(55) |
| `normalization_product` | $4C_1^2\,\delta_1\delta_2\delta_3=P(s)^2=v_0^4$ | Thm 3, (56) |
| `turning_point_delta` | $\delta_1=K_a/H_a$ at a turning point (in division-free form) | (63) |
| `rational_chart` | the energy of $x$ equals $h(1-\mu z^2)^2$ times the energy of $y$ | (29), (67) |
| `fractional_linear_energy` | the substitution $y=A\frac{1-u}{1+u}$ yields an even quartic energy | (9) |
| `fractional_linear_disc`, `_pos` | $D_u=p_u^2-q_u^2=2S(S+p)>0$ for $D<0$ | (13)–(15) |
| `energy_hasDerivAt_zero` | conservation of $\dot x^2+\alpha x^2+\tfrac\beta2x^4+\tfrac\gamma3x^6$ (calculus, `HasDerivAt`) | (26) |
| `velocity_sq_eq_P`, `energy_factor`, `quartic_reduction` | $\dot x^2=P(x^2)$ and the turning-point factorization | §3 |
| `weierstrass_reduction` | Weierstrass normal form $4w^3-g_2w-g_3$ | — |

## Layout

```
CubicQuintic/Basic.lean          definitions: C₁, P, Δ, F, f, g, H, energyCubic
CubicQuintic/Energy.lean         energy conservation, velocity identity
CubicQuintic/Discriminant.lean   the common invariant Δ (Cubic.discr)
CubicQuintic/RationalChart.lean  branch μ = 0, branch μ ≠ 0, normalization theory
CubicQuintic/CubicDuffing.lean   fractional-linear reduction for D < 0
CubicQuintic/Weierstrass.lean    Weierstrass normal form
CubicQuinticAll.lean             everything in one file, for the web editor
scripts/check_certificates.py    independent SymPy check of every ring / linear_combination step
scripts/Axioms.lean              #print axioms for every theorem
```

## Build

```bash
lake exe cache get   # download the precompiled Mathlib
lake build
```

To try it in the browser instead, paste `CubicQuinticAll.lean` into <https://live.lean-lang.org>.

Continuous integration builds the project on every push against current Mathlib. It also checks that the project contains no `sorry` and no extra axioms, and it re-checks every algebraic certificate independently with SymPy.

## Author

Alvaro H. Salas, Department of Mathematics and Statistics, Universidad Nacional de Colombia, Manizales.
