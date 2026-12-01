import R5ChartMass
import R5ExponentialGeometry

/-! Explicit numerical native distance bands and the warped-chart calibration.
No floating point, native_decide, or axiom bridge is used. -/
namespace Erdos670.R5Clipped
open Real Set MeasureTheory intervalIntegral

noncomputable def cLam := cγ/ch
noncomputable def energyAt (t:ℝ) := crossEnergy cR cP cC (cΘ t)
noncomputable def gAt (t:ℝ) := cLam*(energyAt t+ch^2)/2

theorem true_chart_ratio (t : ℝ) :
    (cR*cP*cω*cos (cΘ t))/(cβ*gAt t) = densitySlope t := by
  have hE : 0<energyAt t+ch^2 := by
    have h := Real.neg_one_le_sin (cΘ t)
    norm_num [energyAt,crossEnergy,centralEnergy,cR,cP,cC,ch]
    linarith
  have hd : densitySlope t = cH*cos (cΘ t)/(energyAt t+ch^2) := by
    unfold densitySlope warpedSlope cΘ energyAt crossEnergy centralEnergy cA cB
    congr 1
    unfold cΘ
    ring
  rw [hd]
  unfold gAt cH cB cLam
  field_simp [hE.ne',show ch≠0 by norm_num [ch],show cγ≠0 by norm_num [cγ],
    show cβ≠0 by norm_num [cβ]]

/-- The true exponential profile inherits BOTH derivative matches, not just
a first-order displacement. -/
theorem halfProfile_jet (t : ℝ) :
    HasDerivAt (halfProfile cR cP cC ch cLam (cΘ t)) (gAt t) 0 ∧
      HasDerivAt (deriv (halfProfile cR cP cC ch cLam (cΘ t))) (cLam*gAt t) 0 := by
  let D := energyAt t+ch^2
  have de (x : ℝ) : HasDerivAt (fun y:ℝ => exp (cLam*y)) (exp (cLam*x)*cLam) x := by
    simpa only [Function.comp_apply,id_eq,mul_one] using!
      (Real.hasDerivAt_exp (cLam*x)).comp x ((hasDerivAt_id x).const_mul cLam)
  have h1 (x : ℝ) : HasDerivAt (halfProfile cR cP cC ch cLam (cΘ t))
      (D*(exp (cLam*x)*cLam)/2) x := by
    exact (((de x).const_mul D).sub_const (ch^2)).div_const 2
  constructor
  · convert! h1 0 using 1
    simp only [mul_zero,Real.exp_zero,one_mul,gAt,D]
    ring
  · have e : deriv (halfProfile cR cP cC ch cLam (cΘ t))=
        (fun x => D*(exp (cLam*x)*cLam)/2) := funext (fun x => (h1 x).deriv)
    rw [e]
    convert! (((de 0).mul_const cLam).const_mul D).div_const 2 using 1
    simp only [mul_zero,Real.exp_zero,one_mul,gAt,D]
    ring

/-- Generic AM-GM native cross-root slope, including equality when √E=h. -/
theorem root_slope (t : ℝ) (hp : 0<energyAt t) : cγ≤gAt t/sqrt (energyAt t) := by
  have hpos := Real.sqrt_pos.mpr hp
  have hch : 0<ch := by norm_num [ch]
  rw [le_div_iff₀ hpos]
  unfold gAt cLam
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [le_div_iff₀ hch]
  have he := Real.sq_sqrt hp.le
  have hg : 0≤cγ := by norm_num [cγ]
  nlinarith [mul_nonneg hg (sq_nonneg (sqrt (energyAt t)-ch)),congrArg (fun x:ℝ => cγ*x) he]

/-- Entire macro strong band, not just endpoint samples. -/
theorem macro_root_band {t:ℝ} (ht : t∈Icc (1/2:ℝ) 1) :
    57499/100000 < sqrt (energyAt t) ∧ sqrt (energyAt t)<83614/100000 := by
  have hθ : ∀ u∈Icc (1/2:ℝ) 1, cΘ u∈Icc (-(π/2)) (π/2) := by
    intro u hu
    obtain ⟨ha,hb⟩ := hu
    dsimp [cΘ,cφ,cω]
    constructor <;> linarith [Real.pi_gt_three]
  have hmono {u v : ℝ} (hu : u∈Icc (1/2:ℝ) 1) (hv : v∈Icc (1/2:ℝ) 1) (h : u≤v) :
      sin (cΘ u)≤sin (cΘ v) := by
    apply Real.strictMonoOn_sin.monotoneOn (hθ _ hu) (hθ _ hv)
    dsimp only [cΘ,cω]
    linarith
  have hl := hmono (u:=1/2) (by norm_num) ht ht.1
  have hh := hmono (v:=1) ht (by norm_num) ht.2
  have a := (trig_taylor10 (x:=cΘ (1/2)) (by norm_num [cΘ,cφ,cω])).2
  have b := (trig_taylor10 (x:=cΘ 1) (by norm_num [cΘ,cφ,cω])).2
  have hhlo := (abs_le.mp a).1
  have hhhi := (abs_le.mp b).2
  norm_num [sin9,cΘ,cφ,cω] at hhlo hhhi hl hh
  have hlow : (57499/100000:ℝ)^2<energyAt t := by
    norm_num [energyAt,crossEnergy,centralEnergy,cR,cP,cC,cΘ,cφ,cω]
    linarith
  have hhigh : energyAt t<(83614/100000:ℝ)^2 := by
    norm_num [energyAt,crossEnergy,centralEnergy,cR,cP,cC,cΘ,cφ,cω]
    linarith
  exact ⟨Real.lt_sqrt (by norm_num) |>.mpr hlow,Real.sqrt_lt' (by norm_num) |>.mpr hhigh⟩

/-- Weak/local planar chord and its native derivative on the entire half. -/
theorem macro_local_band {u:ℝ} (hu : u∈Icc 0 (1/2:ℝ)) :
    2*cR*sin (cω*u/2)<57470/100000 ∧ 100099/100000<cR*cω*cos (cω*u/2) := by
  have hlo : 0≤cω*u/2 := by obtain ⟨h,_⟩:=hu; unfold cω; positivity
  have hhi : cω*u/2≤cω/4 := by obtain ⟨_,h⟩:=hu; unfold cω; linarith
  have hp : cω/4≤π/2 := by unfold cω; linarith [Real.pi_gt_three]
  have hs := Real.strictMonoOn_sin.monotoneOn
    (a:=cω*u/2) (b:=cω/4) ⟨by linarith [Real.pi_pos],hhi.trans hp⟩
      ⟨by unfold cω; linarith [Real.pi_pos],hp⟩ hhi
  have hc := Real.strictAntiOn_cos.antitoneOn (a:=cω*u/2) (b:=cω/4)
    ⟨hlo,by linarith [Real.pi_pos]⟩ ⟨by norm_num [cω],by linarith [Real.pi_pos]⟩ hhi
  obtain ⟨ha,hb⟩ := trig_taylor10 (x:=cω/4) (by norm_num [cω])
  have ha' := (abs_le.mp ha).1
  have hb' := (abs_le.mp hb).2
  norm_num [cω,cR,cos8,sin9] at ha' hb' hs hc ⊢
  constructor <;> linarith

end Erdos670.R5Clipped
