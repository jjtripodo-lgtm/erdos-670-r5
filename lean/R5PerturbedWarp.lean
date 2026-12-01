import R5ChartTaylor

/-! Actual perturbed common chart of the literal five-coordinate placement.
The harmless denominator extension below is identical to u'/G on the
working interval and makes the primitive definition globally continuous. -/
namespace Erdos670.R5Clipped
open Real Set MeasureTheory intervalIntegral
noncomputable def cSlope : ℝ := cLam*(2*cR^2-cP^2+cC^2+ch^2)/(2*cC)
noncomputable def cVel : ℝ := sqrt (cSlope^2+(cLam*cP)^2)
def warpI : Set ℝ := Icc (49/100:ℝ) (101/100)
noncomputable def baseSlope (t:ℝ) := cR*cP*cω*cos (cΘ t)
noncomputable def offset (η t:ℝ) := (cVel*η)*t
noncomputable def warpU (η t:ℝ) := energyAt t/2-cC*offset η t+(offset η t)^2/2
noncomputable def warpG (η t:ℝ) := gAt t-cSlope*offset η t
noncomputable def duAt (η t:ℝ) := baseSlope t+(offset η t-cC)*(cVel*η)
noncomputable def dgAt (η t:ℝ) := cLam*baseSlope t-cSlope*(cVel*η)
noncomputable def wSlope (η t:ℝ) := duAt η t/max (1/10) (warpG η t)
noncomputable def trueWarp (η t:ℝ) := ∫ z in (3/4:ℝ)..t, wSlope η z

theorem velocity_bounds : 0<cSlope ∧ cSlope<100 ∧ 0<cVel ∧ cVel<100 := by
  unfold cVel
  have ha : 0<cSlope := by norm_num [cSlope,cLam,cγ,ch,cR,cP,cC]
  refine ⟨ha,by norm_num [cSlope,cLam,cγ,ch,cR,cP,cC],sqrt_pos.mpr (by positivity),?_⟩
  apply (sqrt_lt' (by norm_num : (0:ℝ)<100)).mpr
  norm_num [cSlope,cLam,cγ,ch,cR,cP,cC]

theorem base_window {t:ℝ} (ht:t∈warpI) :
    1/4<energyAt t ∧ energyAt t<2 ∧ 19/100<baseSlope t ∧ baseSlope t<1 ∧
      1/2<gAt t ∧ gAt t<2 := by
  have hang : |cΘ t|≤101/100 := by
    obtain ⟨hl,hh⟩:=ht
    dsimp [cΘ,cφ,cω] at *
    rw [abs_le]
    constructor <;> linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hang 2
  rw [sq_abs] at hsq
  have hc := Real.one_sub_sq_div_two_le_cos (x:=cΘ t)
  have he : 1/4<energyAt t ∧ energyAt t<2 := by
    norm_num [energyAt,crossEnergy,centralEnergy,cR,cP,cC]
    constructor <;> linarith [Real.sin_le_one (cΘ t),Real.neg_one_le_sin (cΘ t)]
  refine ⟨he.1,he.2,?_,?_,?_,?_⟩
  · norm_num [baseSlope,cR,cP,cω];linarith
  · norm_num [baseSlope,cR,cP,cω];linarith [Real.cos_le_one (cΘ t)]
  · norm_num [gAt,cLam,cγ,ch];linarith [he.1]
  · norm_num [gAt,cLam,cγ,ch];linarith [he.2]

theorem warp_derivatives (η t:ℝ) :
    HasDerivAt (warpU η) (duAt η t) t ∧ HasDerivAt (warpG η) (dgAt η t) t := by
  have hθ : HasDerivAt cΘ cω t := by
    simpa only [cΘ,id_eq,mul_one] using! (((hasDerivAt_id t).const_mul cω).const_add (cφ-cω*(3/4)))
  have he : HasDerivAt energyAt (2*baseSlope t) t := by
    convert! ((hθ.sin.const_mul (2*cR*cP)).const_add (centralEnergy cR cP cC)) using 1
    simp only [baseSlope];ring
  have hd : HasDerivAt (offset η) (cVel*η) t := by
    simpa [offset] using! (hasDerivAt_id t).const_mul (cVel*η)
  constructor
  · convert! (((he.div_const 2).sub (hd.const_mul cC)).add ((hd.pow 2).div_const 2)) using 1
    unfold duAt;ring
  · convert! ((((he.add_const (ch^2)).const_mul cLam).div_const 2).sub (hd.const_mul cSlope)) using 1
    unfold dgAt;ring

theorem wSlope_continuous (η:ℝ) : Continuous (wSlope η) := by
  unfold wSlope
  apply Continuous.div
  · unfold duAt baseSlope offset cΘ;fun_prop
  · unfold warpG gAt energyAt crossEnergy offset cΘ;fun_prop
  · exact fun _ => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10) (le_max_left _ _))

theorem trueWarp_deriv (η t:ℝ) : HasDerivAt (trueWarp η) (wSlope η t) t :=
  integral_hasDerivAt_right ((wSlope_continuous η).intervalIntegrable _ _)
    (wSlope_continuous η).aestronglyMeasurable.stronglyMeasurableAtFilter (wSlope_continuous η).continuousAt

end Erdos670.R5Clipped
