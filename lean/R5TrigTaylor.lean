import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One degree-nine complex exponential controls both true real projections.
The bound is uniform on |x|≤1, including negative angles, and is kernel checked. -/
namespace Erdos670.R5Clipped
open Real Finset

noncomputable def cos8 (x : ℝ) := 1-x^2/2+x^4/24-x^6/720+x^8/40320
noncomputable def sin9 (x : ℝ) := x-x^3/6+x^5/120-x^7/5040+x^9/362880

theorem trig_taylor10 {x : ℝ} (hx : |x|≤1) :
    |cos x-cos8 x|≤1/3000000 ∧ |sin x-sin9 x|≤1/3000000 := by
  let z : ℂ := (x:ℂ)*Complex.I
  have hz : ‖z‖≤1 := by simpa [z] using hx
  let P := ∑ i ∈ range 10, z^i / i.factorial
  have h := Complex.exp_bound (x:=z) (n:=10) hz (by decide)
  have hzpow : ‖z‖^10≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hz 10
  have hnorm : ‖Complex.exp z-P‖≤1/3000000 := by
    dsimp only [P]
    apply h.trans
    norm_num [Nat.factorial]
    linarith
  have hpoly : P=(cos8 x:ℂ)+(sin9 x:ℂ)*Complex.I := by
    dsimp [P,z,cos8,sin9]
    push_cast
    have h5 : Complex.I^5=Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
    have h6 : Complex.I^6=-1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
    have h7 : Complex.I^7=-Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
    have h8 : Complex.I^8=1 := by rw [Complex.I_pow_eq_pow_mod]; norm_num
    have h9 : Complex.I^9=Complex.I := by rw [Complex.I_pow_eq_pow_mod]; norm_num
    norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,h5,h6,h7,h8,h9]
    ring
  rw [hpoly] at hnorm
  have hr := (Complex.abs_re_le_norm _).trans hnorm
  have hi := (Complex.abs_im_le_norm _).trans hnorm
  simpa [z,Complex.sub_re,Complex.sub_im] using And.intro hr hi

end Erdos670.R5Clipped
