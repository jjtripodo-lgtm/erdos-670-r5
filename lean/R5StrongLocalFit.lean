import R5LocalErrorAlgebra
import R5CrossHalfSquare
namespace Erdos670.R5Clipped
open Set Real

theorem strong_native_fit {α k M m T t u d w v:ℝ} (B:ScaleBudget α k M m T)
    (hd:T≤d) (hdu:d/M∈Icc (0:ℝ) (1/2)) (ht:u-t=d/M)
    (h₁:t∈Icc (1/2:ℝ) 1) (h₂:u∈Icc (1/2:ℝ) 1)
    (hw:|w-trueWarp (m/k) t|≤m/(2*k^2)) (hv:|v-trueWarp (m/k) u|≤m/(2*k^2)) :
    |dist (k^2 • strong5 cR cP (cΘ u) (rowHeight (m/k) u v))
      (k^2 • strong5 cR cP (cΘ t) (rowHeight (m/k) t w))-k^2*localProfile (m/k) (d/M)|≤1/10^6 := by
  let p:=dist (k^2 • strong5 cR cP (cΘ u) (rowHeight (m/k) u v)) (k^2 • strong5 cR cP (cΘ t) (rowHeight (m/k) t w))
  let L:=k^2*localChord (d/M)
  let q:=k^2*localProfile (m/k) (d/M)
  let Z:=k^2*(rowHeight (m/k) u v-rowHeight (m/k) t w)
  let Z':=cVel*m*(k/M)*d
  obtain ⟨hkp,hMP,hmk,_⟩ := B.pos
  have hdp := B.pos.2.2.2.trans_le hd
  have he : 0≤m/k := div_nonneg hmk.le hkp.le
  have hη := B.eta_tiny.trans (by norm_num : (1/10^24:ℝ)≤1/10^14)
  have hL : d≤L := by
    have hC := (local_profile_band he hη hdu).1
    have hm := mul_le_mul_of_nonneg_right B.hmk (div_nonneg hdp.le hMP.le)
    rw [show M*(d/M)=d by field_simp] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hC (sq_nonneg k))
  have hq : d≤q := hL.trans (mul_le_mul_of_nonneg_left (local_profile_band he hη hdu).2.1 (sq_nonneg _))
  have hp2 : p^2=L^2+Z^2 := by
    unfold p L Z localChord
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k),mul_pow,strong_local_sq,
      show cΘ u-cΘ t=cω*(d/M) by unfold cΘ;rw [←ht];ring]
    ring
  have hq2 : q^2=L^2+Z'^2 := by
    unfold q L Z' localProfile
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp [hkp.ne',hMP.ne']
  have hwa := (row_height_control he hη h₁ hw B.normalized_round.2).2.1
  have hvb := (row_height_control he hη h₂ hv B.normalized_round.2).2.1
  have tri := abs_sub (rowHeight (m/k) u v-offset (m/k) u) (rowHeight (m/k) t w-offset (m/k) t)
  have dyn : Z'=k^2*(offset (m/k) u - offset (m/k) t) := by
    unfold Z' offset
    rw [show cVel*(m/k)*u-cVel*(m/k)*t=cVel*(m/k)*(u-t) by ring,ht]
    field_simp [hkp.ne',hMP.ne']
  have ze : |Z-Z'|≤1000*m := by
    rw [show Z-Z'=k^2*((rowHeight (m/k) u v-offset (m/k) u)-(rowHeight (m/k) t w-offset (m/k) t)) by
      rw [dyn];unfold Z;ring,
      abs_mul,abs_of_nonneg (sq_nonneg k)]
    have res := mul_le_mul_of_nonneg_left (show |(rowHeight (m/k) u v-offset (m/k) u)-(rowHeight (m/k) t w-offset (m/k) t)|≤
      2000*(m/(2*k^2)) by linarith) (sq_nonneg k)
    apply res.trans_eq
    field_simp [hkp.ne'];norm_num
  have hz : |Z'|≤100*m*(k/M)*d := by
    have h1 := mul_le_mul_of_nonneg_right velocity_bounds.2.2.2.le hmk.le
    unfold Z'
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg velocity_bounds.2.2.1.le hmk.le) (div_nonneg hkp.le hMP.le)) hdp.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (div_nonneg hkp.le hMP.le)) hdp.le
  have hZ := square_error ze hz
  apply length_error_of_square (p:=p) (q:=q) dist_nonneg hdp hq
  rw [hp2,hq2,add_sub_add_left_eq_sub]
  have sp := strong_square_budget B hd
  have mp := mul_nonneg (mul_nonneg (sq_nonneg m) (div_nonneg hkp.le hMP.le)) hdp.le
  nlinarith only [hZ,sp,mp,sq_nonneg m]
end Erdos670.R5Clipped
