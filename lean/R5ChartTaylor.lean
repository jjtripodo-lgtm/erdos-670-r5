import R5NativeBands
import R5ChartPartition

/-! A second-order warp comparison in the parameter of the physical strong
curve. No differentiation of a (partial) inverse, and no third derivative of
the inverse or an independently chosen row chart, is required. -/
namespace Erdos670.R5Clipped
open Set Real

theorem derivative_order {s t : ℝ} (hst : s≤t) {f g f' g' : ℝ→ℝ}
    (hf : ∀ z∈Icc s t, HasDerivAt f (f' z) z)
    (hg : ∀ z∈Icc s t, HasDerivAt g (g' z) z)
    (h : ∀ z∈Icc s t, f' z≤g' z) : f t-f s≤g t-g s := by
  have hd (z) (hz : z∈Icc s t) := (hg z hz).sub (hf z hz)
  have H : MonotoneOn (fun z => g z-f z) (Icc s t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => sub_nonneg.mpr (h z (interior_subset hz)))
  have hh := H (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  dsimp at hh
  linarith

/-- Local calibrated Taylor formula expressed directly in the monotone chart.
The derivative-ratio error enters at *quadratic*, not linear, order. -/
theorem chart_taylor_without_inverse {s t A ε : ℝ} (hst : s≤t)
    {W u G w' g' : ℝ→ℝ}
    (dW : ∀ z∈Icc s t, HasDerivAt W (w' z) z)
    (du : ∀ z∈Icc s t, HasDerivAt u (G z*w' z) z)
    (dG : ∀ z∈Icc s t, HasDerivAt G (g' z) z)
    (hw : ∀ z∈Icc s t, 0≤w' z)
    (hg : ∀ z∈Icc s t, |g' z-A*w' z|≤ε*w' z) :
    |u t-u s-G s*(W t-W s)-A*(W t-W s)^2/2| ≤ ε*(W t-W s)^2/2 := by
  let H (z : ℝ) := W z-W s
  have dH (z) (hz : z∈Icc s t) : HasDerivAt H (w' z) z := (dW z hz).sub_const _
  have stage (z : ℝ) (hz : z∈Icc s t) :
      (A-ε)*H z≤G z-G s ∧ G z-G s≤(A+ε)*H z := by
    have sub {v : ℝ} (hv : v∈Icc s z) : v∈Icc s t := ⟨hv.1,hv.2.trans hz.2⟩
    have l := derivative_order hz.1 (fun v hv => (dW v (sub hv)).const_mul (A-ε))
      (fun v hv => dG v (sub hv)) (fun v hv => by linarith [(abs_le.mp (hg v (sub hv))).1])
    have r := derivative_order hz.1 (fun v hv => dG v (sub hv))
      (fun v hv => (dW v (sub hv)).const_mul (A+ε))
      (fun v hv => by linarith [(abs_le.mp (hg v (sub hv))).2])
    unfold H
    constructor <;> linarith
  let Q (b z : ℝ) := G s*H z+b*H z^2/2
  have dQ (b z : ℝ) (hz : z∈Icc s t) :
      HasDerivAt (Q b) ((G s+b*H z)*w' z) z := by
    convert! ((dH z hz).const_mul (G s)).add ((((dH z hz).pow 2).const_mul b).div_const 2) using 1
    ring
  have l := derivative_order hst (fun v hv => dQ (A-ε) v hv) du (fun v hv =>
    mul_le_mul_of_nonneg_right (by linarith [(stage v hv).1]) (hw v hv))
  have r := derivative_order hst du (fun v hv => dQ (A+ε) v hv) (fun v hv =>
    mul_le_mul_of_nonneg_right (by linarith [(stage v hv).2]) (hw v hv))
  simp only [Q,H,sub_self,mul_zero,zero_pow (by decide : 2≠0),zero_div,add_zero,sub_zero] at l r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Erdos670.R5Clipped
