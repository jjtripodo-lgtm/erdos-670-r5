import R5PerturbedWarp

namespace Erdos670.R5Clipped
open Set Real

structure WarpBounds (η t:ℝ) : Prop where
  hoff : 0≤offset η t ∧ offset η t≤102*η
  he : 1/4<energyAt t ∧ energyAt t<2
  hs : 19/100<baseSlope t ∧ baseSlope t<1
  hg : 1/2<gAt t ∧ gAt t<2
  dup : |duAt η t-baseSlope t|≤1000*η
  gpert : |warpG η t-gAt t|≤11000*η
  dgp : |dgAt η t-cLam*baseSlope t|≤10000*η
  duBand : 18/100<duAt η t ∧ duAt η t<2
  gBand : 49/100<warpG η t ∧ warpG η t<3
  wExact : wSlope η t=duAt η t/warpG η t
  wBand : 1/20<wSlope η t ∧ wSlope η t<5
  uBand : 1/10<warpU η t ∧ warpU η t≤energyAt t/2
  wclose : |wSlope η t-baseSlope t/gAt t|≤100000*η
  curv : |dgAt η t-cLam*gAt t*wSlope η t|≤1000000*η

theorem physical_warp_bounds {η t:ℝ} (h0 : 0≤η) (hη : η≤1/10^14) (ht:t∈warpI) :
    WarpBounds η t := by
  obtain ⟨ha0,ha,hv0,hv⟩ := velocity_bounds
  obtain ⟨he1,he2,hs1,hs2,hg1,hg2⟩ := base_window ht
  have ht0 : 0≤t := by linarith [ht.1]
  have hD0 : 0≤offset η t := by unfold offset;positivity
  have hD : offset η t≤102*η := by
    have hh := mul_le_mul (a:=cVel) (b:=100) hv.le ht.2 ht0 (by norm_num)
    unfold offset
    nlinarith only [mul_le_mul_of_nonneg_right hh h0,h0]
  have hsm : offset η t≤1/1000 := by linarith
  have hde : |duAt η t-baseSlope t|≤1000*η := by
    simp only [duAt,add_sub_cancel_left,abs_mul,abs_of_nonneg h0,abs_of_pos hv0]
    have hd : |offset η t-cC|≤1 := by rw [abs_le];unfold cC;constructor <;>linarith
    have hh := mul_le_mul hd (mul_le_mul_of_nonneg_right hv.le h0) (by positivity) (by norm_num)
    linarith
  have hge : |warpG η t-gAt t|≤11000*η := by
    rw [warpG,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos ha0,abs_of_nonneg hD0]
    nlinarith only [mul_le_mul ha.le hD hD0 (by norm_num),h0]
  have hdg : |dgAt η t-cLam*baseSlope t|≤10000*η := by
    rw [dgAt,sub_sub_cancel_left,abs_neg,abs_mul,abs_mul,abs_of_pos ha0,abs_of_pos hv0,abs_of_nonneg h0]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul ha.le hv.le hv0.le (by norm_num)) h0
    linarith
  have hu1 : 18/100<duAt η t := by linarith [(abs_le.mp hde).1]
  have hu2 : duAt η t<2 := by linarith [(abs_le.mp hde).2]
  have hG1 : 49/100<warpG η t := by linarith [(abs_le.mp hge).1]
  have hG2 : warpG η t<3 := by linarith [(abs_le.mp hge).2]
  have hG : 0<warpG η t := by linarith
  have hg : 0<gAt t := by linarith
  have hw : wSlope η t=duAt η t/warpG η t := by rw [wSlope,max_eq_right (by linarith)]
  have hwl : 1/20<wSlope η t := by rw [hw,lt_div_iff₀ hG];linarith
  have hwh : wSlope η t<5 := by rw [hw,div_lt_iff₀ hG];linarith
  have hU1 : 1/10<warpU η t := by unfold warpU cC;nlinarith only [he1,hsm,sq_nonneg (offset η t)]
  have hU2 : warpU η t≤energyAt t/2 := by
    unfold warpU cC
    nlinarith only [mul_le_mul_of_nonneg_right hsm hD0,hD0]
  have eqW : warpG η t*wSlope η t=duAt η t := by rw [hw];field_simp
  have wa : |wSlope η t|≤5 := abs_le.mpr ⟨by linarith,hwh.le⟩
  have p := mul_le_mul hge wa (abs_nonneg _) (by positivity)
  rw [←abs_mul] at p
  have q := abs_sub_le (gAt t*wSlope η t) (duAt η t) (baseSlope t)
  have hh : gAt t*wSlope η t-duAt η t=-(warpG η t-gAt t)*wSlope η t := by rw [←eqW];ring
  rw [hh,neg_mul,abs_neg] at q
  have J : |gAt t*wSlope η t-baseSlope t|≤56000*η := by linarith
  have K : |wSlope η t-baseSlope t/gAt t|≤120000*η := by
    rw [show wSlope η t-baseSlope t/gAt t=(gAt t*wSlope η t-baseSlope t)/gAt t by field_simp,
      abs_div,abs_of_pos hg,div_le_iff₀ hg]
    nlinarith only [J,mul_le_mul_of_nonneg_right hg1.le h0,h0]
  have ws4 : |wSlope η t|≤41/10 := by
    rw [abs_of_pos (by linarith),hw,div_le_iff₀ hG]
    linarith
  have pp := mul_le_mul hge ws4 (abs_nonneg _) (by positivity)
  rw [←abs_mul] at pp
  have J' : |gAt t*wSlope η t-baseSlope t|≤47000*η := by linarith
  have K' : |wSlope η t-baseSlope t/gAt t|≤100000*η := by
    rw [show wSlope η t-baseSlope t/gAt t=(gAt t*wSlope η t-baseSlope t)/gAt t by field_simp,
      abs_div,abs_of_pos hg,div_le_iff₀ hg]
    nlinarith only [J',mul_le_mul_of_nonneg_right hg1.le h0,h0]
  have hl : |cLam|≤2 := by norm_num [cLam,cγ,ch]
  have wwe := mul_le_mul hl J' (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at wwe
  have tri := abs_sub_le (dgAt η t) (cLam*baseSlope t) (cLam*gAt t*wSlope η t)
  rw [show cLam*baseSlope t-cLam*gAt t*wSlope η t=-(cLam*(gAt t*wSlope η t-baseSlope t)) by ring,abs_neg] at tri
  exact ⟨⟨hD0,hD⟩,⟨he1,he2⟩,⟨hs1,hs2⟩,⟨hg1,hg2⟩,hde,hge,hdg,⟨hu1,hu2⟩,⟨hG1,hG2⟩,
    hw,⟨hwl,hwh⟩,⟨hU1,hU2⟩,K',by linarith⟩

end Erdos670.R5Clipped
