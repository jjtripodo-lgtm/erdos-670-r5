import R5WarpBounds

namespace Erdos670.R5Clipped
open Set Real

theorem macro_root_margin {t:ℝ} (ht : t∈Icc (1/2:ℝ) 1) :
    574994/1000000 < sqrt (energyAt t) ∧ sqrt (energyAt t)<836135/1000000 := by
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
  have hlow : (574994/1000000:ℝ)^2<energyAt t := by
    norm_num [energyAt,crossEnergy,centralEnergy,cR,cP,cC,cΘ,cφ,cω]
    linarith
  have hhigh : energyAt t<(836135/1000000:ℝ)^2 := by
    norm_num [energyAt,crossEnergy,centralEnergy,cR,cP,cC,cΘ,cφ,cω]
    linarith
  exact ⟨Real.lt_sqrt (by norm_num) |>.mpr hlow,Real.sqrt_lt' (by norm_num) |>.mpr hhigh⟩

/-- Weak/local planar chord and its native derivative on the entire half. -/
theorem macro_chord_margin {u:ℝ} (hu : u∈Icc 0 (1/2:ℝ)) :
    2*cR*sin (cω*u/2)<574697/1000000 ∧ 100099/100000<cR*cω*cos (cω*u/2) := by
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

noncomputable def localChord (u:ℝ) := 2*cR*sin (cω*u/2)
noncomputable def localProfile (η u:ℝ) := sqrt (localChord u^2+(cVel*η*u)^2)

theorem chord_advance {a b:ℝ} (ha:a∈Icc (0:ℝ) (1/2)) (hb:b∈Icc (0:ℝ) (1/2)) (hab:a≤b) :
    100099/100000*(b-a)≤localChord b-localChord a := by
  have d (z:ℝ) : HasDerivAt localChord (cR*cω*cos (cω*z/2)) z := by
    convert! (((((hasDerivAt_id z).const_mul cω).div_const 2).sin).const_mul (2*cR)) using 1
    simp only [id_eq];ring
  have H := derivative_order hab (fun z _ => (hasDerivAt_id z).const_mul (100099/100000:ℝ)) (fun z _ => d z)
    (fun z hz => by simpa using (macro_local_band (show z∈Icc (0:ℝ) (1/2) from ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩)).2.le)
  simp only [id_eq] at H
  linarith

theorem local_profile_band {η u:ℝ} (h0:0≤η) (hη:η≤1/10^14) (hu:u∈Icc (0:ℝ) (1/2)) :
    u≤localChord u ∧ localChord u≤localProfile η u ∧
    localProfile η u≤(1+100*η)*localChord u ∧ localProfile η u<574699/1000000 := by
  have c := chord_advance (a:=0) (by norm_num) hu hu.1
  simp [localChord] at c
  have hc : u≤localChord u := by unfold localChord; linarith [hu.1]
  have hL := hu.1.trans hc
  have hV := velocity_bounds
  have hB : 0≤cVel*η*u := by exact mul_nonneg (mul_nonneg hV.2.2.1.le h0) hu.1
  have hsmall : cVel*η*u≤100*η*localChord u := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hV.2.2.2.le h0) hc hu.1 (by positivity)
  have hll : localChord u≤localProfile η u := by
    unfold localProfile
    apply (Real.le_sqrt hL (by positivity)).mpr
    linarith [sq_nonneg (cVel*η*u)]
  have hU : localProfile η u≤localChord u+cVel*η*u := by
    unfold localProfile
    apply (Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩)
    nlinarith only [mul_nonneg hL hB]
  have hh := (macro_chord_margin hu).1
  change localChord u<_ at hh
  have p := mul_le_mul (a:=cVel) (b:=100) hV.2.2.2.le hη h0 (by norm_num)
  have p' := mul_le_mul p hu.2 hu.1 (by norm_num)
  exact ⟨hc,hll,by linarith,by linarith⟩

theorem local_profile_advance {η a b:ℝ} (h0:0≤η) (hη:η≤1/10^14)
    (ha:a∈Icc (0:ℝ) (1/2)) (hb:b∈Icc (0:ℝ) (1/2)) (hab:a<b) :
    100098/100000*(b-a)≤localProfile η b-localProfile η a := by
  obtain ⟨hca,hqa,hba,_⟩ := local_profile_band h0 hη ha
  obtain ⟨hcb,hqb,hbb,_⟩ := local_profile_band h0 hη hb
  have ca := ha.1.trans hca
  have cb : 0<localChord b := (lt_of_le_of_lt ha.1 hab).trans_le hcb
  have d := chord_advance ha hb hab.le
  have ds (u:ℝ) : (localProfile η u)^2=localChord u^2+(cVel*η*u)^2 := Real.sq_sqrt (by positivity)
  have hp : (cVel*η*a)^2≤(cVel*η*b)^2 := by
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 hab.le 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have sl : 100098/100000*(b-a)*(1+100*η)≤localChord b-localChord a := by
    have e := mul_le_mul_of_nonneg_left hη (sub_nonneg.mpr hab.le)
    nlinarith only [d,e,hab.le]
  have f := mul_le_mul_of_nonneg_right sl (add_nonneg cb.le ca)
  have qsum : localProfile η b+localProfile η a≤(1+100*η)*(localChord b+localChord a) := by linarith
  have pre := mul_le_mul_of_nonneg_left qsum (show 0≤100098/100000*(b-a) by linarith)
  have res : 100098/100000*(b-a)*(localProfile η b+localProfile η a)≤
      (localProfile η b-localProfile η a)*(localProfile η b+localProfile η a) := by
    nlinarith only [f,pre,ds a,ds b,hp]
  exact (mul_le_mul_iff_left₀ (by linarith : 0<localProfile η b+localProfile η a)).mp res

end Erdos670.R5Clipped
