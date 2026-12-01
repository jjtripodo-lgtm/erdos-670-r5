import R5CrossHalfSquare
import R5LocalProfile
namespace Erdos670.R5Clipped
open Set Real
noncomputable def crossProfile (η w:ℝ) := sqrt (2*warpF η w)

/-- On the entire padded image the actual square-root profile has an ordered
finite-difference slope, across rows as well as across columns in a row. -/
theorem cross_profile_advance {η w v t u : ℝ} (h0:0≤η) (hη:η≤1/10^14)
    (ht:t∈Icc (1/2:ℝ) 1) (hu:u∈Icc (1/2:ℝ) 1)
    (hw:|w-trueWarp η t|≤1/2000) (hv:|v-trueWarp η u|≤1/2000) (h:w≤v) :
    10019/10000*(v-w)≤crossProfile η v-crossProfile η w := by
  obtain ⟨ha,ea⟩:=warp_inverse_inside h0 hη ht hw
  obtain ⟨hb,eb⟩:=warp_inverse_inside h0 hη hu hv
  have hab : warpInv η w≤warpInv η v := by
    by_contra! hn
    have hl:=(warp_advance h0 hη hb ha hn.le).1
    rw [ea,eb] at hl
    linarith
  have H := warp_root_advance h0 hη ha hb hab
  rw [ea,eb] at H
  exact H

theorem cross_profile_band {η t w : ℝ} (h0:0≤η) (hη:η≤1/10^14)
    (ht:t∈Icc (1/2:ℝ) 1) (hw:|w-trueWarp η t|≤2*η) :
    574993/1000000<crossProfile η w ∧ crossProfile η w<836136/1000000 := by
  have ht' : t∈warpI:=⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨ha,ea⟩ := warp_inverse_inside h0 hη ht (hw:=hw.trans (by linarith))
  have Bt:=physical_warp_bounds h0 hη ht'
  have Ba:=physical_warp_bounds h0 hη ha
  have H:=(frame_lipschitz h0 hη ha ht').1
  rw [ea] at H
  change |warpF η w-warpU η t|≤_ at H
  have hshift : |warpU η t-energyAt t/2|≤2*η := by
    rw [abs_of_nonpos (sub_nonpos.mpr Bt.uBand.2)]
    unfold warpU cC
    nlinarith only [Bt.hoff.2,sq_nonneg (offset η t),h0]
  have triangle := abs_sub_le (warpF η w) (warpU η t) (energyAt t/2)
  have hu : 0≤2*warpF η w := by change 0≤2*warpU η (warpInv η w);linarith [Ba.uBand.1]
  have he : 0≤energyAt t := by linarith [Bt.he.1]
  have hh := sqrt_error_mul hu (sqrt_nonneg (energyAt t))
  rw [sq_sqrt he,show 2*warpF η w-energyAt t=2*(warpF η w-energyAt t/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  obtain ⟨ml,mh⟩:=macro_root_margin ht
  have scale := mul_le_mul_of_nonneg_left (show 1/2≤sqrt (energyAt t) by linarith) (abs_nonneg (sqrt (2*warpF η w)-sqrt (energyAt t)))
  have hd : |crossProfile η w-sqrt (energyAt t)|≤32*η := by unfold crossProfile; linarith
  obtain ⟨hl,hr⟩:=abs_le.mp hd
  constructor <;> linarith

/-- Closeness of *true unscaled Euclidean distance* to the shared key profile. -/
theorem actual_cross_root_error {η t w δ x θ : ℝ} (h0:0≤η) (hη:η≤1/10^14)
    (ht:t∈Icc (1/2:ℝ) 1) (hδ:|w-trueWarp η t|≤δ) (hd:δ≤η) (hx:0≤x) (hxu:x≤η) :
    |dist (weak5 cR cP cC ch cLam θ x) (strong5 cR cP (cΘ t) (rowHeight η t w))-crossProfile η (w+x)|
      ≤5*(2000000000*η*x^2+110000*δ*x+10*x^3) := by
  have harg : |w+x-trueWarp η t|≤1/2000 := by
    rw [show w+x-trueWarp η t=(w-trueWarp η t)+x by ring]
    linarith [abs_add_le (w-trueWarp η t) x,abs_of_nonneg hx]
  obtain ⟨hb,_⟩:=warp_inverse_inside h0 hη ht harg
  have b:=physical_warp_bounds h0 hη hb
  let d := dist (weak5 cR cP cC ch cLam θ x) (strong5 cR cP (cΘ t) (rowHeight η t w))
  have h := cross_row_actual_error (θ:=θ) h0 hη ht hδ hd hx hxu
  change |d^2/2-warpF η (w+x)|≤_ at h
  have hp : 0≤2*warpF η (w+x) := by unfold warpF;linarith [b.uBand.1]
  have hs : 2/5≤crossProfile η (w+x) := by
    unfold crossProfile
    apply (Real.le_sqrt (by norm_num) hp).mpr
    unfold warpF;linarith [b.uBand.1]
  have p:=sqrt_error_mul (sq_nonneg d) (sqrt_nonneg (2*warpF η (w+x)))
  rw [sqrt_sq (show 0≤d from dist_nonneg),sq_sqrt hp,
    show d^2-2*warpF η (w+x)=2*(d^2/2-warpF η (w+x)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at p
  have q:=mul_le_mul_of_nonneg_left hs (abs_nonneg (d-crossProfile η (w+x)))
  change |d-crossProfile η (w+x)| * crossProfile η (w+x)≤_ at p
  linarith
end Erdos670.R5Clipped
