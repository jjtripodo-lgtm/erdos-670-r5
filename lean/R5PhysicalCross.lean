import R5CrossProfile
import R5ScaleBudget

namespace Erdos670.R5Clipped
open Real Set

/-- After scaling, actual Euclidean distances lie within **one millionth**
of the common-key profile. Every integer row is allowed provided it is the
nearest representative in its mandated residue class. -/
theorem physical_cross_fit {α k M m T t θ w x : ℝ} (B:ScaleBudget α k M m T)
    (ht:t∈Icc (1/2:ℝ) 1) (hround:|w-trueWarp (m/k) t|≤m/(2*k^2))
    (hx:0≤x) (hxu:x≤m/k) :
    |dist (k^2 • weak5 cR cP cC ch cLam θ x) (k^2 • strong5 cR cP (cΘ t) (rowHeight (m/k) t w))
      -k^2*crossProfile (m/k) (w+x)|≤1/10^6 := by
  have hn := div_nonneg B.pos.2.2.1.le B.pos.1.le
  have he := B.eta_tiny.trans (by norm_num : (1/10^24:ℝ)≤1/10^14)
  have raw := actual_cross_root_error (θ:=θ) hn he ht hround B.normalized_round.2 hx hxu
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k),←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg k)]
  exact (mul_le_mul_of_nonneg_left raw (sq_nonneg k)).trans (B.cross_budget hx hxu)

end Erdos670.R5Clipped
