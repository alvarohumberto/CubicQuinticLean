import Mathlib

set_option autoImplicit false

noncomputable section

namespace CubicQuintic

-- THEOREM 1: Energy factorization

theorem energy_factor (a b c A x : ℝ) :
    a*(A^2-x^2)
    + b/2*(A^4-x^4)
    + c/3*(A^6-x^6)
    =
    (A^2-x^2)*
    (a+b/2*(A^2+x^2)
    +c/3*(A^4+A^2*x^2+x^4)) := by
  ring


-- THEOREM 2: Quartic reduction

theorem quartic_reduction
    (a b c C x v : ℝ)
    (h : v^2+a*x^2+b/2*x^4+c/3*x^6=C) :
    (2*x*v)^2 =
    4*C*x^2-4*a*x^4
    -2*b*x^6-4*c/3*x^8 := by
  linear_combination 4*x^2*h


-- Weierstrass invariants

def g2 (a b C : ℝ) : ℝ :=
  4*a^2/3+2*b*C

def g3 (a b c C : ℝ) : ℝ :=
  8*a^3/27+2*a*b*C/3+4*c*C^2/3


-- THEOREM 3: Weierstrass reduction

theorem weierstrass_reduction
    (a b c C w : ℝ) :
    4*(w+a/3)^3
    -4*a*(w+a/3)^2
    -2*b*C*(w+a/3)
    -4*c*C^2/3
    =
    4*w^3-g2 a b C*w-g3 a b c C := by
  unfold g2 g3
  ring


-- THEOREM 4: Rational Jacobi transformation

theorem rational_chart
    (a b c h H l m z : ℝ)
    (h1 : b*h+4*a*l-12*H*l^2-16*H*m=0)
    (h2 : c*h^2-3*a*l^2+12*H*l^3
          -48*H*l*m+12*a*m=0) :
    2*H*h*(1+l*z+m*z^2)^3
    -a*h*z*(1+l*z+m*z^2)^2
    -b*h^2*z^2*(1+l*z+m*z^2)/2
    -c*h^3*z^3/3
    =
    h*(1-m*z^2)^2*
    (2*H-(a-6*H*l)*z+2*H*m*z^2) := by
  linear_combination
    (-h*z^2*(1+l*z+m*z^2)/2)*h1
    + (-h*z^3/3)*h2


-- THEOREM 5: Energy derivative

theorem energy_derivative
    (u v : ℝ → ℝ) (a b c t : ℝ)
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v
      (-(a*u t+b*(u t)^3+c*(u t)^5)) t) :
    HasDerivAt
      (fun s => (v s)^2+a*(u s)^2
        +b/2*(u s)^4+c/3*(u s)^6)
      0 t := by
  have h1 := hv.fun_pow 2
  have h2 := (hu.fun_pow 2).const_mul a
  have h3 := (hu.fun_pow 4).const_mul (b/2)
  have h4 := (hu.fun_pow 6).const_mul (c/3)
  have h := ((h1.add h2).add h3).add h4
  convert h using 1 <;> norm_num <;> ring

end CubicQuintic

end


-- VERIFICATION OF ALL FIVE THEOREMS

#print axioms CubicQuintic.energy_factor
#print axioms CubicQuintic.quartic_reduction
#print axioms CubicQuintic.weierstrass_reduction
#print axioms CubicQuintic.rational_chart
#print axioms CubicQuintic.energy_derivative
