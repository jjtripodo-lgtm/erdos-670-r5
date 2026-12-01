import R5WarpBounds
namespace Erdos670.R5Clipped
open Set Real MeasureTheory intervalIntegral

noncomputable def warpInv (η w:ℝ) := Function.invFunOn (trueWarp η) warpI w
noncomputable def warpF (η w:ℝ) := warpU η (warpInv η w)

theorem warp_advance {η a b:ℝ} (h0 : 0≤η) (hη : η≤1/10^14) (ha:a∈warpI) (hb:b∈warpI)
    (hab : a≤b) : (b-a)/20≤trueWarp η b-trueWarp η a ∧ trueWarp η b-trueWarp η a≤5*(b-a) := by
  have B (v:ℝ) (hv:v∈Icc a b) := physical_warp_bounds h0 hη (show v∈warpI from ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩)
  have h := derivative_order hab (fun v _ => (hasDerivAt_id v).div_const 20) (fun v _ => trueWarp_deriv η v)
    (fun v hv => by simpa using (B v hv).wBand.1.le)
  have h' := derivative_order hab (fun v _ => trueWarp_deriv η v) (fun v _ => (hasDerivAt_id v).const_mul 5)
    (fun v hv => by simpa using (B v hv).wBand.2.le)
  simp only [id_eq] at h h'
  constructor <;> linarith

theorem warp_inverse_inside {η t w : ℝ} (h0 : 0≤η) (hη : η≤1/10^14)
    (ht:t∈Icc (1/2:ℝ) 1) (hw : |w-trueWarp η t|≤1/2000) :
    warpInv η w∈warpI ∧ trueWarp η (warpInv η w)=w := by
  have ht' : t∈warpI := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hL := (warp_advance h0 hη (a:=49/100) (by norm_num [warpI]) ht' ht'.1).1
  have hR := (warp_advance h0 hη ht' (b:=101/100) (by norm_num [warpI]) ht'.2).1
  have hw' := abs_le.mp hw
  have hpre : ∃ a∈warpI, trueWarp η a=w := by
    apply intermediate_value_Icc (by norm_num : (49/100:ℝ)≤101/100)
      (fun u _ => (trueWarp_deriv η u).continuousAt.continuousWithinAt)
    constructor <;> linarith [hw'.1,hw'.2,ht.1,ht.2]
  exact Function.invFunOn_pos hpre

theorem warp_preimage_distance {η a b:ℝ} (h0:0≤η) (hη:η≤1/10^14) (ha:a∈warpI) (hb:b∈warpI) :
    |a-b|≤20*|trueWarp η a-trueWarp η b| := by
  rcases le_total a b with h|h
  · have hw := (warp_advance h0 hη ha hb h).1
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith
  · have hw := (warp_advance h0 hη hb ha h).1
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith

theorem warp_root_advance {η a b:ℝ} (h0:0≤η) (hη:η≤1/10^14)
    (ha:a∈warpI) (hb:b∈warpI) (hab:a≤b) :
    10019/10000*(trueWarp η b-trueWarp η a)≤sqrt (2*warpU η b)-sqrt (2*warpU η a) := by
  have B (v:ℝ) (hv:v∈Icc a b) := physical_warp_bounds h0 hη (show v∈warpI from ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩)
  have h := derivative_order hab (fun v _ => (trueWarp_deriv η v).const_mul (10019/10000))
    (fun v hv => (((warp_derivatives η v).1.const_mul 2).sqrt (by linarith [(B v hv).uBand.1])))
    (fun v hv => by
      have bnd := B v hv
      have hE : 0<energyAt v := by linarith [bnd.he.1]
      have hR : 1/2<sqrt (energyAt v) := (lt_sqrt (by norm_num)).mpr (by linarith [bnd.he.1])
      have hU : 0<sqrt (2*warpU η v) := sqrt_pos.mpr (by linarith [bnd.uBand.1])
      have hle := Real.sqrt_le_sqrt (show 2*warpU η v≤energyAt v by linarith [bnd.uBand.2])
      have rs := (le_div_iff₀ (sqrt_pos.mpr hE)).mp (root_slope v hE)
      unfold cγ at rs
      have hG : 10019/10000*sqrt (2*warpU η v)≤warpG η v := by linarith [(abs_le.mp bnd.gpert).1]
      have eqW : warpG η v*wSlope η v=duAt η v := by rw [bnd.wExact];field_simp [show warpG η v≠0 by linarith [bnd.gBand.1]]
      have pay := mul_le_mul_of_nonneg_right hG (show 0≤wSlope η v by linarith [bnd.wBand.1])
      rw [eqW] at pay
      apply (le_div_iff₀ (by positivity)).mpr
      linarith)
  linarith

theorem warp_chart_stride {η a b:ℝ} (h0:0≤η) (hη:η≤1/10^14) (ha:a∈Icc (1/2:ℝ) 1)
    (hb:b∈Icc (1/2:ℝ) 1) (hab:a≤b) :
    9999/10000*cβ*(chartPrim b-chartPrim a)≤trueWarp η b-trueWarp η a := by
  have h := derivative_order hab (fun v _ => (integral_hasDerivAt_right
    (continuous_densitySlope.intervalIntegrable (μ:=volume) (1/2) v)
    continuous_densitySlope.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_densitySlope.continuousAt).const_mul (9999/10000*cβ)) (fun v _ => trueWarp_deriv η v)
    (fun v hv => by
      have hs : v∈Icc (1/2:ℝ) 1 := ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
      have BB := physical_warp_bounds h0 hη (show v∈warpI from ⟨by linarith [hs.1],by linarith [hs.2]⟩)
      have hgpos : gAt v≠0 := by linarith [BB.hg.1]
      have cal : cβ*densitySlope v=baseSlope v/gAt v := by rw [←true_chart_ratio];unfold baseSlope;field_simp [hgpos,show cβ≠0 by norm_num [cβ]]
      have sx := (slope_band hs).1
      have lo := (abs_le.mp BB.wclose).1
      rw [←cal] at lo
      norm_num [cβ] at lo ⊢
      linarith)
  change _*chartPrim b-_*chartPrim a≤_ at h
  linarith

end Erdos670.R5Clipped
