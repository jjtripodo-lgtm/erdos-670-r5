import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Literal five-coordinate register underlying CED #239/#243.
Coordinates 4 and 5 are shared axes, not abstract lengths. -/
namespace Erdos670.R5Clipped
open Real
abbrev E5 := EuclideanSpace ℝ (Fin 5)
noncomputable def vec5 (a b c d e : ℝ) : E5 :=
  WithLp.toLp 2 ![a,b,c,d,e]

theorem vec5_dist_sq (a b c d e u v w x y : ℝ) :
    dist (vec5 a b c d e) (vec5 u v w x y)^2 =
      (a-u)^2+(b-v)^2+(c-w)^2+(d-x)^2+(e-y)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [vec5,Fin.sum_univ_succ,Real.dist_eq, sq_abs]
  ring

noncomputable def centralEnergy (R P C : ℝ) := 2*R^2+P^2+C^2
noncomputable def crossEnergy (R P C θ : ℝ) := centralEnergy R P C + 2*R*P*sin θ
noncomputable def normalY (P l x : ℝ) := P*(1-exp (l*x))
noncomputable def normalRad (R P C h l x : ℝ) :=
  (centralEnergy R P C+h^2)*exp (l*x)-h^2-2*R^2-P^2*exp (2*(l*x))
noncomputable def normalZ (R P C h l x : ℝ) := sqrt (normalRad R P C h l x)
noncomputable def halfProfile (R P C h l θ x : ℝ) :=
  ((crossEnergy R P C θ+h^2)*exp (l*x)-h^2)/2
noncomputable def weak5 (R P C h l θ x : ℝ) : E5 :=
  vec5 (R*cos θ) (R*sin θ) 0 (normalY P l x) (normalZ R P C h l x)
noncomputable def strong5 (R P θ z : ℝ) : E5 :=
  vec5 0 0 (R*cos θ) (R*sin θ+P) z

/-- Any weak angle, any strong angle. Nonnegativity of the weak radicand is
essential: the real square root truncates negative inputs. -/
theorem literal_cross_half_square (R P C h l θA θB x z : ℝ)
    (hrad : 0≤normalRad R P C h l x) :
    (dist (weak5 R P C h l θA x) (strong5 R P θB z))^2/2 =
      halfProfile R P C h l θB x-normalZ R P C h l x*z+z^2/2 := by
  have hz : normalZ R P C h l x ^ 2 = normalRad R P C h l x := Real.sq_sqrt hrad
  have htrig (t : ℝ) := Real.sin_sq_add_cos_sq t
  have he : exp (2*(l*x)) = (exp (l*x))^2 := by rw [two_mul, Real.exp_add,pow_two]
  rw [weak5,strong5,vec5_dist_sq]
  unfold halfProfile crossEnergy normalY
  unfold normalRad at hz
  rw [he] at hz
  linear_combination (R^2 / 2) * htrig θA + (R^2 / 2) * htrig θB + hz/2

theorem normalZ_zero (R P C h l : ℝ) (hC : 0≤C) : normalZ R P C h l 0 = C := by
  unfold normalZ normalRad centralEnergy
  simp only [mul_zero,Real.exp_zero,mul_one]
  rw [show 2*R^2+P^2+C^2+h^2-h^2-2*R^2-P^2 = C^2 by ring,Real.sqrt_sq hC]

/-- After the strong height is chosen against the COMMON warp F at row w,
the complete five-dimensional mixed term survives, including its sign. -/
theorem anchored_cross_half_square (R P C h l θA θB x Fw : ℝ)
    (hweak : 0≤normalRad R P C h l x)
    (hstrong : 0 ≤ 2*Fw-crossEnergy R P C θB+C^2) :
    let z := C - sqrt (2*Fw-crossEnergy R P C θB+C^2)
    (dist (weak5 R P C h l θA x) (strong5 R P θB z))^2/2 =
      Fw+halfProfile R P C h l θB x-halfProfile R P C h l θB 0-
        (normalZ R P C h l x-C)*z := by
  dsimp only
  rw [literal_cross_half_square R P C h l θA θB x _ hweak]
  have hh : halfProfile R P C h l θB 0 = crossEnergy R P C θB/2 := by
    simp [halfProfile]
  rw [hh]
  linear_combination (Real.sq_sqrt hstrong)/2

/-- Both owners use precisely the same two-dimensional circle chord. -/
theorem circle_chord_sq (R a b : ℝ) :
    (R*cos a-R*cos b)^2+(R*sin a-R*sin b)^2 =
      (2*R*sin ((a-b)/2))^2 := by
  have hsub := Real.cos_sub a b
  have hdouble := Real.cos_two_mul ((a-b)/2)
  rw [show (2:ℝ)*((a-b)/2)=a-b by ring] at hdouble
  linear_combination R^2 * Real.sin_sq_add_cos_sq a + R^2 * Real.sin_sq_add_cos_sq b +
    2*R^2*hsub - 2*R^2*hdouble - 4*R^2*Real.sin_sq_add_cos_sq ((a-b)/2)

theorem weak_local_sq (R P C h l a b x y : ℝ) :
    dist (weak5 R P C h l a x) (weak5 R P C h l b y)^2 =
      (2*R*sin ((a-b)/2))^2+(normalY P l x-normalY P l y)^2+
      (normalZ R P C h l x-normalZ R P C h l y)^2 := by
  rw [weak5,weak5,vec5_dist_sq,circle_chord_sq]
  ring

theorem strong_local_sq (R P a b z t : ℝ) :
    dist (strong5 R P a z) (strong5 R P b t)^2 =
      (2*R*sin ((a-b)/2))^2+(z-t)^2 := by
  rw [strong5,strong5,vec5_dist_sq]
  linear_combination circle_chord_sq R a b

end Erdos670.R5Clipped
