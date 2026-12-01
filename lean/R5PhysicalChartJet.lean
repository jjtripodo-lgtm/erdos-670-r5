import R5WarpInverse
namespace Erdos670.R5Clipped
open Set Real

theorem chart_lipschitz {η a b c:ℝ} {f df:ℝ→ℝ} (ha:a∈warpI) (hb:b∈warpI)
    (der : ∀ v∈warpI, HasDerivAt f (df v) v)
    (bd : ∀ v∈warpI, |df v|≤c*wSlope η v) (hc:0≤c) :
    |f a-f b|≤c*|trueWarp η a-trueWarp η b| := by
  have H {x y:ℝ} (hx:x∈warpI) (hy:y∈warpI) (hxy:x≤y) :
      |f y-f x|≤c*|trueWarp η y-trueWarp η x| := by
    have V {v:ℝ} (hv:v∈Icc x y) : v∈warpI := ⟨hx.1.trans hv.1,hv.2.trans hy.2⟩
    have l := derivative_order hxy (fun v _ => (trueWarp_deriv η v).const_mul (-c)) (fun v hv => der v (V hv))
      (fun v hv => by linarith [(abs_le.mp (bd v (V hv))).1])
    have u := derivative_order hxy (fun v hv => der v (V hv)) (fun v _ => (trueWarp_deriv η v).const_mul c)
      (fun v hv => (abs_le.mp (bd v (V hv))).2)
    have q := mul_le_mul_of_nonneg_left (le_abs_self (trueWarp η y-trueWarp η x)) hc
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rcases le_total b a with h|h
  · exact H hb ha h
  · rw [abs_sub_comm (f a),abs_sub_comm (trueWarp η a)]
    exact H ha hb h

theorem frame_lipschitz {η a b:ℝ} (h0:0≤η) (hη:η≤1/10^14) (ha:a∈warpI) (hb:b∈warpI) :
    |warpU η a-warpU η b|≤3*|trueWarp η a-trueWarp η b| ∧
    |warpG η a-warpG η b|≤60*|trueWarp η a-trueWarp η b| ∧
    |gAt a-gAt b|≤40*|trueWarp η a-trueWarp η b| := by
  have B (v) (hv:v∈warpI) := physical_warp_bounds h0 hη hv
  have dd (v) : HasDerivAt gAt (cLam*baseSlope v) v := by
    have hh := (warp_derivatives 0 v).2
    rw [show warpG 0=gAt by funext t;simp [warpG,offset]] at hh
    simpa [dgAt] using hh
  have hl : 0≤cLam ∧ cLam≤2 := by norm_num [cLam,cγ,ch]
  have sg (v) (hv:v∈warpI) : |cLam*baseSlope v|≤2 := by
    have b := B v hv
    rw [abs_mul,abs_of_nonneg hl.1,abs_of_pos (by linarith [b.hs.1])]
    nlinarith only [mul_le_mul hl.2 b.hs.2.le (by linarith [b.hs.1]) (by norm_num)]
  refine ⟨chart_lipschitz ha hb (fun v _ => (warp_derivatives η v).1) (fun v hv => ?_) (by norm_num),
    chart_lipschitz ha hb (fun v _ => (warp_derivatives η v).2) (fun v hv => ?_) (by norm_num),
    chart_lipschitz ha hb (fun v _ => dd v) (fun v hv => ?_) (by norm_num)⟩
  · have b:=B v hv
    rw [abs_of_pos (by linarith [b.duBand.1]),b.wExact,←mul_div_assoc,le_div_iff₀ (by linarith [b.gBand.1])]
    nlinarith only [mul_le_mul_of_nonneg_right b.gBand.2.le (by linarith [b.duBand.1] : 0≤duAt η v)]
  · have b:=B v hv
    have z:=abs_sub_le (dgAt η v) (cLam*baseSlope v) 0
    simp only [sub_zero] at z
    linarith [b.dgp,sg v hv,b.wBand.1]
  · linarith [sg v hv,(B v hv).wBand.1]

/-- Taylor control on the actual common chart, even when its rounded start
is above or below the row's latitude.  There is a quadratic η error and a
mixed δx term; a first-order O(ηx) error would not survive physical scaling. -/
theorem actual_warp_row_jet {η t a b δ x:ℝ} (h0:0≤η) (hη:η≤1/10^14)
    (ht:t∈warpI) (ha:a∈warpI) (hb:b∈warpI)
    (hδ : |trueWarp η a-trueWarp η t|≤δ) (hd:δ≤η)
    (hx : trueWarp η b-trueWarp η a=x) (hx0:0≤x) (hxu:x≤η) :
    |warpU η b-warpU η a-warpG η t*x-cLam*gAt t*x^2/2|≤15000000*η*x^2+60*δ*x := by
  have hab : a≤b := by
    by_contra! hn
    have h := (warp_advance h0 hη hb ha hn.le).1
    linarith
  have wz (v : ℝ) (hv:v∈Icc a b) : |trueWarp η v-trueWarp η t|≤2*η := by
    have hV : v∈warpI := ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
    have h1 := (warp_advance h0 hη ha hV hv.1).1
    have h2 := (warp_advance h0 hη hV hb hv.2).1
    have h3 := abs_sub_le (trueWarp η v) (trueWarp η a) (trueWarp η t)
    rw [abs_of_nonneg (by linarith [hv.1] : 0≤trueWarp η v-trueWarp η a)] at h3
    linarith [hv.2]
  have htay := chart_taylor_without_inverse (A:=cLam*gAt t) (ε:=30000000*η) hab (fun v _ => trueWarp_deriv η v)
    (fun v hv => by
      have hV : v∈warpI := ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
      have BB := physical_warp_bounds h0 hη hV
      convert! (warp_derivatives η v).1 using 1
      rw [BB.wExact];field_simp [show warpG η v≠0 by linarith [BB.gBand.1]])
    (fun v _ => (warp_derivatives η v).2)
    (fun v hv => by
      have hV : v∈warpI := ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
      linarith [(physical_warp_bounds h0 hη hV).wBand.1])
    (fun v hv => by
      have hV : v∈warpI := ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
      have BB := physical_warp_bounds h0 hη hV
      have p := (frame_lipschitz h0 hη hV ht).2.2
      have q := wz v hv
      have hl : |cLam|≤2 := by norm_num [cLam,cγ,ch]
      have hgv : |gAt v-gAt t|≤80*η := by linarith
      have hsmall := mul_le_mul hl hgv (abs_nonneg _) (by norm_num)
      have T := abs_sub_le (dgAt η v) (cLam*gAt v*wSlope η v) (cLam*gAt t*wSlope η v)
      rw [show cLam*gAt v*wSlope η v-cLam*gAt t*wSlope η v=(cLam*(gAt v-gAt t))*wSlope η v by ring,
        abs_mul,abs_mul,abs_of_pos (show 0<wSlope η v by linarith [BB.wBand.1])] at T
      have mulh:=mul_le_mul_of_nonneg_right hsmall (show 0≤wSlope η v by linarith [BB.wBand.1])
      nlinarith only [T,BB.curv,mulh,mul_le_mul_of_nonneg_right BB.wBand.1.le h0,mul_nonneg h0 (show 0≤wSlope η v by linarith [BB.wBand.1])])
  rw [hx] at htay
  have hgt := (frame_lipschitz h0 hη ha ht).2.1
  have hg : |warpG η a-warpG η t|≤60*δ := by linarith
  have hp := mul_le_mul_of_nonneg_right hg hx0
  let Z := warpU η b-warpU η a-cLam*gAt t*x^2/2
  have tri := abs_sub_le Z (warpG η a*x) (warpG η t*x)
  rw [show warpG η a*x-warpG η t*x=(warpG η a-warpG η t)*x by ring,abs_mul,abs_of_nonneg hx0] at tri
  unfold Z at tri
  rw [show warpU η b-warpU η a-cLam*gAt t*x^2/2-warpG η a*x=warpU η b-warpU η a-warpG η a*x-cLam*gAt t*x^2/2 by ring,
      show warpU η b-warpU η a-cLam*gAt t*x^2/2-warpG η t*x=warpU η b-warpU η a-warpG η t*x-cLam*gAt t*x^2/2 by ring] at tri
  linarith

end Erdos670.R5Clipped
