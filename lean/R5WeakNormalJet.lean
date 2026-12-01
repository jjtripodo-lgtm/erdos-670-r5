import R5WarpBounds
namespace Erdos670.R5Clipped
open Set Real Finset

/-- Rationalize on the genuine nonnegative square-root branch. -/
theorem sqrt_error_mul {B v:ℝ} (hB:0≤B) (hv:0≤v) :
    |sqrt B-v| * v≤|B-v^2| := by
  have h := mul_le_mul_of_nonneg_left (show v≤sqrt B+v by linarith [sqrt_nonneg B]) (abs_nonneg (sqrt B-v))
  rw [show sqrt B+v=|sqrt B+v| by rw [abs_of_nonneg (by positivity)],←abs_mul] at h
  simpa only [show (sqrt B-v)*(sqrt B+v)=B-v^2 by nlinarith [sq_sqrt hB]] using h

theorem weak_normal_jet {x : ℝ} (hx:0≤x) (hu:x≤1/10^14) :
    0<normalRad cR cP cC ch cLam x ∧
    |normalY cP cLam x-(-cLam*cP*x)|≤4*x^2 ∧
    |normalZ cR cP cC ch cLam x-cC-cSlope*x|≤1000000*x^2 := by
  have hl0 : 0<cLam := by norm_num [cLam,cγ,ch]
  have hl : cLam<2 := by norm_num [cLam,cγ,ch]
  have h1 : |cLam*x|≤1 := by rw [abs_of_nonneg (by positivity)];nlinarith [mul_le_mul_of_nonneg_right hl.le hx]
  have h2 : |2*(cLam*x)|≤1 := by rw [abs_of_nonneg (by positivity)];nlinarith [mul_le_mul_of_nonneg_right hl.le hx]
  let A := centralEnergy cR cP cC+ch^2
  let a := fun y:ℝ => exp y-1-y
  have hA : |A|≤2 := by norm_num [A,centralEnergy,cR,cP,cC,ch]
  have hP : |cP|≤1 := by norm_num [cP]
  have hP2 : |cP^2|≤1 := by norm_num [cP]
  have ha1 : |a (cLam*x)|≤4*x^2 := by
    apply (Real.abs_exp_sub_one_sub_id_le h1).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num [cLam,cγ,ch]) (sq_nonneg _)
  have ha2 : |a (2*(cLam*x))|≤16*x^2 := by
    apply (Real.abs_exp_sub_one_sub_id_le h2).trans
    rw [←mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num [cLam,cγ,ch]) (sq_nonneg _)
  have nY := mul_le_mul hP ha1 (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at nY
  have hA1 := mul_le_mul hA ha1 (abs_nonneg _) (by norm_num)
  have hB2 := mul_le_mul hP2 ha2 (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at hA1 hB2
  have hS : cSlope^2≤10000 := by norm_num [cSlope,cLam,cγ,ch,cR,cP,cC]
  have hAx : cSlope^2*x^2≤10000*x^2 := mul_le_mul_of_nonneg_right hS (sq_nonneg x)
  let B := normalRad cR cP cC ch cLam x
  let v := cC+cSlope*x
  have hlin : 2*cC*cSlope=cLam*(A-2*cP^2) := by norm_num [cSlope,cLam,cγ,ch,cR,cP,cC,A,centralEnergy]
  have e : B-v^2=A*a (cLam*x)-cP^2*a (2*(cLam*x))-cSlope^2*x^2 := by
    dsimp only [B,v,a,normalRad,A,centralEnergy] at *
    linear_combination -x*hlin
  have herr : |B-v^2|≤10024*x^2 := by
    rw [e,abs_le]
    obtain ⟨l₁,r₁⟩:=abs_le.mp hA1
    obtain ⟨l₂,r₂⟩:=abs_le.mp hB2
    constructor <;> nlinarith only [l₁,r₁,l₂,r₂,hAx,mul_nonneg (sq_nonneg cSlope) (sq_nonneg x)]
  have hv : cC≤v := by dsimp [v]; linarith [mul_nonneg velocity_bounds.1.le hx]
  have hB : 0<B := by
    have x2 := pow_le_pow_left₀ hx hu 2
    have v2 := pow_le_pow_left₀ (show 0≤cC by norm_num [cC]) hv 2
    norm_num [cC] at v2
    nlinarith only [v2,x2,(abs_le.mp herr).1]
  have hz := (sqrt_error_mul hB.le (by linarith [show 0<cC by norm_num [cC]] : 0≤v)).trans herr
  have hp := mul_le_mul_of_nonneg_left hv (abs_nonneg (sqrt B-v))
  have hbound : |sqrt B-v|≤1000000*x^2 := by
    norm_num [cC] at hp
    linarith [sq_nonneg x]
  refine ⟨hB,?_,?_⟩
  · rw [show normalY cP cLam x-(-cLam*cP*x)=-(cP*a (cLam*x)) by unfold normalY a;ring,abs_neg]
    linarith
  · simpa only [v,B,normalZ,sub_add_eq_sub_sub] using hbound

theorem profile_cubic {t x:ℝ} (ht:t∈warpI) (hx:0≤x) (hu:x≤1/10^14) :
    |halfProfile cR cP cC ch cLam (cΘ t) x-halfProfile cR cP cC ch cLam (cΘ t) 0
      -gAt t*x-cLam*gAt t*x^2/2|≤10*x^3 := by
  let z := cLam*x
  have h0 : 0≤z := by unfold z cLam cγ ch;positivity
  have hh : z≤1 := by unfold z cLam cγ ch;linarith
  have h := Real.exp_bound (n:=3) (x:=z) (by rwa [abs_of_nonneg h0]) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg h0] at h
  let rem := exp z-(1+z+z^2/2)
  have hr : |rem|≤2*x^3 := by
    dsimp [rem,z,cLam,cγ,ch] at h ⊢
    apply h.trans
    ring_nf
    nlinarith [pow_nonneg hx 3]
  have e : halfProfile cR cP cC ch cLam (cΘ t) x-halfProfile cR cP cC ch cLam (cΘ t) 0
      -gAt t*x-cLam*gAt t*x^2/2=(energyAt t+ch^2)/2*rem := by
    unfold halfProfile gAt energyAt rem z
    simp only [mul_zero,exp_zero,mul_one];ring
  have b := base_window ht
  have hD : |(energyAt t+ch^2)/2|≤2 := by rw [abs_le];norm_num [ch]; constructor <;>linarith [b.1,b.2.1]
  rw [e,abs_mul]
  nlinarith only [mul_le_mul hD hr (abs_nonneg _) (by norm_num),pow_nonneg hx 3]
end Erdos670.R5Clipped
