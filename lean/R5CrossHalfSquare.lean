import R5WeakNormalJet
import R5PhysicalChartJet

/-! The row height and full weak/strong cross error are for the literal original
five-coordinate placement; the same warp, row and rounded key occur throughout. -/
namespace Erdos670.R5Clipped
open Real Set
noncomputable def rowHeight (η t w:ℝ) :=
  cC-sqrt (2*warpF η w-energyAt t+cC^2)

theorem row_height_control {η t w δ : ℝ} (h0:0≤η) (hη:η≤1/10^14) (ht:t∈Icc (1/2:ℝ) 1)
    (hδ:|w-trueWarp η t|≤δ) (hd:δ≤η) :
    0<2*warpF η w-energyAt t+cC^2 ∧ |rowHeight η t w-offset η t|≤1000*δ ∧
    |rowHeight η t w|≤1200*η := by
  have ht' : t∈warpI := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨ha,hwa⟩:=warp_inverse_inside h0 hη ht (hw:=hδ.trans (by linarith))
  have B := physical_warp_bounds h0 hη ht'
  have hdiff := (frame_lipschitz h0 hη ha ht').1
  rw [hwa] at hdiff
  change |warpF η w-warpU η t|≤3*|w-trueWarp η t| at hdiff
  let rad := 2*warpF η w-energyAt t+cC^2
  let v := cC-offset η t
  have eqn : rad-v^2=2*(warpF η w-warpU η t) := by unfold rad v warpU;ring
  have hrad : |rad-v^2|≤6*δ := by rw [eqn,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have vv : 6/1000≤v := by unfold v cC;linarith [B.hoff.2]
  have rpos : 0<rad := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6/1000) vv 2
    nlinarith [(abs_le.mp hrad).1]
  have hz := (sqrt_error_mul rpos.le (by linarith : 0≤v)).trans hrad
  have coeff := mul_le_mul_of_nonneg_left vv (abs_nonneg (sqrt rad-v))
  have he : |rowHeight η t w-offset η t|≤1000*δ := by
    change |cC-sqrt rad-offset η t|≤_
    rw [show cC-sqrt rad-offset η t=-(sqrt rad-v) by dsimp [v];ring,abs_neg]
    linarith
  have tri := abs_sub_le (rowHeight η t w) (offset η t) 0
  simp only [sub_zero,abs_of_nonneg B.hoff.1] at tri
  exact ⟨rpos,he,by linarith [B.hoff.2]⟩

theorem cross_row_actual_error {η t w δ x θ : ℝ} (h0:0≤η) (hη:η≤1/10^14)
    (ht:t∈Icc (1/2:ℝ) 1) (hδ:|w-trueWarp η t|≤δ) (hd:δ≤η) (hx:0≤x) (hxu:x≤η) :
    |(dist (weak5 cR cP cC ch cLam θ x) (strong5 cR cP (cΘ t) (rowHeight η t w)))^2/2
      -warpF η (w+x)|≤2000000000*η*x^2+110000*δ*x+10*x^3 := by
  have ht' : t∈warpI := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hdu := (abs_nonneg _).trans hδ
  obtain ⟨ha,hwa⟩ := warp_inverse_inside h0 hη ht (hw:=hδ.trans (by linarith))
  have harg : |w+x-trueWarp η t|≤1/2000 := by
    rw [show w+x-trueWarp η t=(w-trueWarp η t)+x by ring]
    linarith [abs_add_le (w-trueWarp η t) x,abs_of_nonneg hx]
  obtain ⟨hb,hwb⟩ := warp_inverse_inside h0 hη ht harg
  have hδ' : |trueWarp η (warpInv η w)-trueWarp η t|≤δ := by rw [hwa]; exact hδ
  have step : trueWarp η (warpInv η (w+x))-trueWarp η (warpInv η w)=x := by rw [hwa,hwb];ring
  have hj := actual_warp_row_jet h0 hη ht' ha hb hδ' hd step hx hxu
  change |warpF η (w+x)-warpF η w-warpG η t*x-cLam*gAt t*x^2/2|≤_ at hj
  obtain ⟨hbZ,hheight,hZH⟩ := row_height_control h0 hη ht hδ hd
  obtain ⟨hWr,_,hWZ⟩ := weak_normal_jet hx (hxu.trans hη)
  have hP := profile_cubic ht' hx (hxu.trans hη)
  have H := anchored_cross_half_square cR cP cC ch cLam θ (cΘ t) x (warpF η w) hWr.le hbZ.le
  change (dist _ (strong5 cR cP (cΘ t) (rowHeight η t w)))^2/2=_ at H
  rw [H]
  let eP := halfProfile cR cP cC ch cLam (cΘ t) x-halfProfile cR cP cC ch cLam (cΘ t) 0-gAt t*x-cLam*gAt t*x^2/2
  let eF := warpF η (w+x)-warpF η w-warpG η t*x-cLam*gAt t*x^2/2
  let eZ := normalZ cR cP cC ch cLam x-cC-cSlope*x
  let z := rowHeight η t w
  have p1 := mul_le_mul hWZ hZH (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg x))
  have hSl : |cSlope*x|≤100*x := by
    rw [abs_mul,abs_of_pos velocity_bounds.1,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right velocity_bounds.2.1.le hx
  have p2 := mul_le_mul hSl hheight (abs_nonneg _) (by positivity)
  rw [←abs_mul] at p1 p2
  change |eZ*z|≤_ at p1
  change |cSlope*x*(z-offset η t)|≤_ at p2
  change |eP|≤_ at hP
  change |eF|≤_ at hj
  have err : |eP-eF-eZ*z-cSlope*x*(z-offset η t)|≤_ := abs_sub (eP-eF-eZ*z) (cSlope*x*(z-offset η t))
  have t2 := abs_sub (eP-eF) (eZ*z)
  have t1 := abs_sub eP eF
  have eq : warpF η w+halfProfile cR cP cC ch cLam (cΘ t) x-halfProfile cR cP cC ch cLam (cΘ t) 0-
        (normalZ cR cP cC ch cLam x-cC)*rowHeight η t w-warpF η (w+x)=eP-eF-eZ*z-cSlope*x*(z-offset η t) := by
    unfold eP eF eZ z warpG;ring
  change |warpF η w+_ - _ - (normalZ cR cP cC ch cLam x-cC)*rowHeight η t w -warpF η (w+x)|≤_
  rw [eq]
  nlinarith only [err,t1,t2,hP,hj,p1,p2,mul_nonneg h0 (sq_nonneg x),mul_nonneg hdu hx]

end Erdos670.R5Clipped
