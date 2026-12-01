import R5ChartMass

/-! Finite partition of the actual chart.  All complete bins have accumulated
slope integral Δ, and the possibly shorter last bin is kept, not dropped. -/
namespace Erdos670.R5Clipped
open Real Set MeasureTheory intervalIntegral

theorem continuous_densitySlope : Continuous densitySlope := by
  have hden (t : ℝ) : cA+cB*sin ((cφ-cω*(3/4))+cω*t) ≠ 0 := by
    have h := Real.neg_one_le_sin ((cφ-cω*(3/4))+cω*t)
    norm_num [cA,cB,cR,cP,cC,ch] at *
    linarith
  unfold densitySlope warpedSlope
  fun_prop (disch := exact hden _)

theorem slope_band {x : ℝ} (hx : x∈Icc (1/2:ℝ) 1) : 1/4≤densitySlope x ∧ densitySlope x≤2 := by
  have hang : |cΘ x|≤1 := by obtain ⟨h,h'⟩:=hx; rw [abs_le]; dsimp [cΘ,cφ,cω]; constructor <;> linarith
  have he := Real.cos_bound hang
  have hcos : (1/2:ℝ)-5/96≤cos (cΘ x) := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hang 2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hang 4
    rw [sq_abs] at h2
    nlinarith only [(abs_le.mp he).1,h2,h4]
  change 1/4≤cH*cos (cΘ x)/(cA+cB*sin (cΘ x)) ∧ cH*cos (cΘ x)/(cA+cB*sin (cΘ x))≤2
  have hd : 0<cA+cB*sin (cΘ x) := by
    norm_num [cA,cB,cR,cP,cC,ch]; linarith [Real.neg_one_le_sin (cΘ x)]
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  norm_num [cH,cA,cB,cR,cP,cC,ch,cω,cγ,cβ]
  constructor <;> linarith [Real.sin_le_one (cΘ x),Real.neg_one_le_sin (cΘ x),Real.cos_le_one (cΘ x)]

noncomputable def chartPrim (x:ℝ) := ∫ t in (1/2:ℝ)..x, densitySlope t

theorem chartPrim_advance {x y : ℝ} (hx : (1/2:ℝ)≤x) (hxy : x≤y) (hy : y≤1) :
    (y-x)/4≤chartPrim y-chartPrim x ∧ chartPrim y-chartPrim x≤2*(y-x) := by
  have hi (u v : ℝ) := continuous_densitySlope.intervalIntegrable (μ:=volume) u v
  have h := intervalIntegral.integral_add_adjacent_intervals (hi (1/2) x) (hi x y)
  have hcell {z : ℝ} (hz : z∈Icc x y) := slope_band (show z∈Icc (1/2:ℝ) 1 from ⟨hx.trans hz.1,hz.2.trans hy⟩)
  have hl := intervalIntegral.integral_mono_on (f:=fun _ => (1/4:ℝ)) hxy
    intervalIntegral.intervalIntegrable_const (hi x y) (fun _ h => (hcell h).1)
  have hh := intervalIntegral.integral_mono_on (g:=fun _ => (2:ℝ)) hxy (hi x y)
    intervalIntegral.intervalIntegrable_const (fun _ h => (hcell h).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hl hh
  unfold chartPrim
  constructor <;> linarith

theorem chart_partition {Δ : ℝ} (hΔ : 0<Δ) :
    ∃ (L:ℕ) (a:ℕ→ℝ),
      0<L ∧ (L:ℝ)≤1/Δ+1 ∧ a 0=1/2 ∧ a L=1 ∧ Monotone a ∧
      (∀ i, (1/2:ℝ)≤a i ∧ a i≤1) ∧
      (∀ i, chartPrim (a i)=min ((i:ℝ)*Δ) (chartPrim 1)) ∧
      (∀ i, i<L → 0<chartPrim (a (i+1))-chartPrim (a i) ∧
        chartPrim (a (i+1))-chartPrim (a i)≤Δ) := by
  have hzero : chartPrim (1/2)=0 := by simp [chartPrim]
  have hp := chartPrim_advance (x:=1/2) (y:=1) (by norm_num) (by norm_num) (by norm_num)
  rw [hzero,sub_zero] at hp
  have htot : 0<chartPrim 1 := by linarith [hp.1]
  have hu : chartPrim 1≤1 := by linarith [hp.2]
  have hmono : StrictMonoOn chartPrim (Icc (1/2:ℝ) 1) := by
    intro x hx y hy hxy
    linarith [(chartPrim_advance hx.1 hxy.le hy.2).1]
  have hcont : Continuous chartPrim := intervalIntegral.continuous_primitive
    (fun x y => continuous_densitySlope.intervalIntegrable (μ:=volume) x y) _
  have hex (i : ℕ) : ∃ x∈Icc (1/2:ℝ) 1, chartPrim x=min ((i:ℝ)*Δ) (chartPrim 1) := by
    apply intermediate_value_Icc (by norm_num) hcont.continuousOn
    exact ⟨hzero ▸ le_min (by positivity) htot.le,min_le_right ..⟩
  choose a ha he using hex
  let L := ⌈chartPrim 1/Δ⌉₊
  have hL : 0<L := Nat.ceil_pos.mpr (div_pos htot hΔ)
  have hLb : (L:ℝ)≤1/Δ+1 := by
    have h := Nat.ceil_lt_add_one (div_nonneg htot.le hΔ.le)
    change (L:ℝ)<_ at h
    linarith [div_le_div_of_nonneg_right hu hΔ.le]
  have hlast : chartPrim 1 ≤ (L:ℝ)*Δ := (div_le_iff₀ hΔ).mp (Nat.le_ceil _)
  have last := he L
  rw [min_eq_right hlast] at last
  have hz := he 0
  simp only [Nat.cast_zero,zero_mul,min_eq_left htot.le] at hz
  refine ⟨L,a,hL,hLb,hmono.injOn (ha 0) (by norm_num) (hz.trans hzero.symm),
    hmono.injOn (ha L) (by norm_num) last,?_,ha,he,?_⟩
  · intro i j hij
    apply (hmono.le_iff_le (ha i) (ha j)).mp
    rw [he,he]
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hΔ.le)
  · intro i hi
    have hi' : (i:ℝ)*Δ<chartPrim 1 := (lt_div_iff₀ hΔ).mp (Nat.lt_ceil.mp hi)
    rw [he,he,Nat.cast_add_one,min_eq_left hi'.le]
    constructor
    · apply sub_pos.mpr (lt_min ?_ hi')
      linarith
    · linarith [min_le_left (((i:ℝ)+1)*Δ) (chartPrim 1)]

end Erdos670.R5Clipped
