import R5ChartConcave
import R5TrigTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Seven actual secant integrals certify the retained continuum mass. The
nonuniform eight rational vertices do not sample the interior without proof:
the globally concave clipped density lies above every secant. -/
namespace Erdos670.R5Clipped
open Real Set intervalIntegral MeasureTheory

theorem continuous_density : Continuous density := by
  have hn (t : ℝ) : cA+cB*sin ((cφ-cω*(3/4))+cω*t) ≠ 0 := by
    have h := Real.neg_one_le_sin ((cφ-cω*(3/4))+cω*t)
    norm_num [cA,cB,cR,cP,cC,ch] at *
    linarith
  unfold density densitySlope warpedSlope
  fun_prop (disch := exact hn _)

/-- Directed rational lower certificate for one actual physical chart position. -/
theorem density_node_lower {t v : ℝ} (hx : |cΘ t|≤1) (hv : 0≤v) (h1 : v≤1)
    (h : v*(cA+cB*(sin9 (cΘ t)+1/3000000)) ≤ cH*(cos8 (cΘ t)-1/3000000)) :
    v≤density t := by
  obtain ⟨hc,hs⟩ := trig_taylor10 hx
  have hB : 0≤cB := by norm_num [cB,cR,cP]
  have hH : 0≤cH := by norm_num [cH,cB,cR,cP,ch,cω,cγ,cβ]
  have hden : 0<cA+cB*sin (cΘ t) := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (cΘ t)) hB
    norm_num [cA,cB,cR,cP,cC,ch] at *
    linarith
  change v≤min 1 (cH*cos (cΘ t)/(cA+cB*sin (cΘ t)))
  apply le_min h1 ((le_div_iff₀ hden).mpr ?_)
  have hsin : sin (cΘ t)≤sin9 (cΘ t)+1/3000000 := by linarith [(abs_le.mp hs).2]
  have hcos : cos8 (cΘ t)-1/3000000≤cos (cΘ t) := by linarith [(abs_le.mp hc).1]
  calc
    _ ≤ v*(cA+cB*(sin9 (cΘ t)+1/3000000)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hsin hB) _) hv
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hcos hH

/-- Any two certified node values can be integrated through the *whole* interval. -/
theorem density_secant {u v U V : ℝ} (hu : 1/2≤u) (huv : u<v) (hv : v≤1)
    (hU : U≤density u) (hV : V≤density v) :
    (v-u)*(U+V)/2 ≤ ∫ t in u..v, density t := by
  let b := (V-U)/(v-u)
  let ℓ := fun x:ℝ => x*b+(U-u*b)
  have hpos := sub_pos.mpr huv
  have hlin (x : ℝ) (hx : x∈Icc u v) : ℓ x≤density x := by
    let α := (v-x)/(v-u)
    let β := (x-u)/(v-u)
    have ha : 0≤α := div_nonneg (sub_nonneg.mpr hx.2) hpos.le
    have hb : 0≤β := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have hab : α+β=1 := by dsimp [α,β]; field_simp; ring
    have he := density_concave.2 (x:=u) (y:=v) ⟨hu,huv.le.trans hv⟩ ⟨hu.trans huv.le,hv⟩ ha hb hab
    simp only [smul_eq_mul] at he
    have hpt : α*u+β*v=x := by dsimp [α,β]; field_simp; ring
    rw [hpt] at he
    have hval : ℓ x=α*U+β*V := by dsimp [ℓ,b,α,β]; field_simp; ring
    rw [hval]
    exact (add_le_add (mul_le_mul_of_nonneg_left hU ha) (mul_le_mul_of_nonneg_left hV hb)).trans he
  have hl : (∫ x in u..v, ℓ x) = (v-u)*(U+V)/2 := by
    unfold ℓ
    have hc₁ : Continuous (fun x:ℝ => x*b) := by fun_prop
    have hc₂ : Continuous (fun _:ℝ => U-u*b) := continuous_const
    rw [intervalIntegral.integral_add (hc₁.intervalIntegrable (μ:=volume) u v)
      (hc₂.intervalIntegrable (μ:=volume) u v),intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    dsimp [b]
    field_simp
    ring
  rw [←hl]
  have hcont : Continuous ℓ := (continuous_id.mul continuous_const).add continuous_const
  exact intervalIntegral.integral_mono_on huv.le (hcont.intervalIntegrable ..) (continuous_density.intervalIntegrable ..) hlin

private theorem node0 : (801719/1000000:ℝ) ≤ density (1/2:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

private theorem node1 : (1720099/2000000:ℝ) ≤ density (21/40:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

private theorem node2 : (9122173/10000000:ℝ) ≤ density (11/20:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

private theorem node3 : (598837/625000:ℝ) ≤ density (23/40:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

private theorem node4 : (9999931/10000000:ℝ) ≤ density (1203/2000:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

private theorem node5 : (1/1:ℝ) ≤ density (119/125:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

private theorem node6 : (4878359/5000000:ℝ) ≤ density (39/40:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

private theorem node7 : (4725919/5000000:ℝ) ≤ density (1/1:ℝ) := by
  apply density_node_lower <;> norm_num [cΘ,cφ,cω,cA,cB,cH,cγ,cβ,cR,cP,ch,cC,cos8,sin9]

/-- Seven nonuniform secants pay the full continuum retention integral. -/
theorem chart_mass_lower : (19789597239/20000000000:ℝ) ≤ (1/2:ℝ) + ∫ t in (1/2:ℝ)..1, density t := by
  have h0 := density_secant (by norm_num) (by norm_num) (by norm_num) node0 node1
  have h1 := density_secant (by norm_num) (by norm_num) (by norm_num) node1 node2
  have h2 := density_secant (by norm_num) (by norm_num) (by norm_num) node2 node3
  have h3 := density_secant (by norm_num) (by norm_num) (by norm_num) node3 node4
  have h4 := density_secant (by norm_num) (by norm_num) (by norm_num) node4 node5
  have h5 := density_secant (by norm_num) (by norm_num) (by norm_num) node5 node6
  have h6 := density_secant (by norm_num) (by norm_num) (by norm_num) node6 node7
  have hi (u v : ℝ) := continuous_density.intervalIntegrable (μ:=volume) u v
  have j1 := intervalIntegral.integral_add_adjacent_intervals (hi (1/2:ℝ) (21/40:ℝ)) (hi (21/40:ℝ) (11/20:ℝ))
  have j2 := intervalIntegral.integral_add_adjacent_intervals (hi (1/2:ℝ) (11/20:ℝ)) (hi (11/20:ℝ) (23/40:ℝ))
  have j3 := intervalIntegral.integral_add_adjacent_intervals (hi (1/2:ℝ) (23/40:ℝ)) (hi (23/40:ℝ) (1203/2000:ℝ))
  have j4 := intervalIntegral.integral_add_adjacent_intervals (hi (1/2:ℝ) (1203/2000:ℝ)) (hi (1203/2000:ℝ) (119/125:ℝ))
  have j5 := intervalIntegral.integral_add_adjacent_intervals (hi (1/2:ℝ) (119/125:ℝ)) (hi (119/125:ℝ) (39/40:ℝ))
  have j6 := intervalIntegral.integral_add_adjacent_intervals (hi (1/2:ℝ) (39/40:ℝ)) (hi (39/40:ℝ) (1/1:ℝ))
  norm_num at *
  linarith

end Erdos670.R5Clipped
