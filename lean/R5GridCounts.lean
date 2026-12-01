import R5ChartPartition
import R5ActualSelection

/-! The common Singer source is sampled at ordinary representatives z.val/M.
Both endpoints of every cell are rounded with directed NATURAL CEILINGS. -/
namespace Erdos670.R5Clipped
open Finset MeasureTheory
variable {M : ℕ} [NeZero M]

noncomputable def gridBand (M : ℕ) [NeZero M] (u v : ℝ) : Finset (ZMod M) :=
  univ.filter (fun z => u≤(z.val:ℝ)/(M:ℝ) ∧ (z.val:ℝ)/(M:ℝ)<v)

theorem gridBand_card {u v : ℝ} (_h0 : 0≤u) (_huv : u≤v) (hv : v≤1) :
    (gridBand M u v).card = ⌈(M:ℝ)*v⌉₊ - ⌈(M:ℝ)*u⌉₊ := by
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  let lo := ⌈(M:ℝ)*u⌉₊
  let hi := ⌈(M:ℝ)*v⌉₊
  have hhi : hi≤M := Nat.ceil_le.mpr (by nlinarith [mul_le_mul_of_nonneg_left hv hM.le])
  have heq : (Ico lo hi).image (fun j:ℕ => (j:ZMod M))=gridBand M u v := by
    ext z
    simp only [gridBand,mem_filter,mem_univ,true_and,mem_image,mem_Ico]
    constructor
    · rintro ⟨j,⟨hj,hj'⟩,rfl⟩
      rw [ZMod.val_natCast_of_lt (hj'.trans_le hhi),le_div_iff₀ hM,div_lt_iff₀ hM]
      exact ⟨by simpa only [mul_comm u] using Nat.ceil_le.mp hj,
        by simpa only [mul_comm v] using Nat.lt_ceil.mp hj'⟩
    · rintro ⟨h,h'⟩
      rw [le_div_iff₀ hM] at h
      rw [div_lt_iff₀ hM] at h'
      exact ⟨z.val,⟨Nat.ceil_le.mpr (by simpa only [mul_comm u] using h),
        Nat.lt_ceil.mpr (by simpa only [mul_comm v] using h')⟩,ZMod.natCast_zmod_val z⟩
  rw [←heq,card_image_of_injOn (fun i hi' j hj' e => ?eq),Nat.card_Ico]
  case eq =>
    have he := congrArg ZMod.val e
    simpa only [ZMod.val_natCast_of_lt ((mem_Ico.mp hi').2.trans_le hhi),
      ZMod.val_natCast_of_lt ((mem_Ico.mp hj').2.trans_le hhi)] using he

/-- One grid point of discretization error, for ANY ordinary half-open cell. -/
theorem gridBand_error {u v:ℝ} (h0 : 0≤u) (huv : u≤v) (hv : v≤1) :
    |((gridBand M u v).card:ℝ)-(M:ℝ)*(v-u)|≤1 := by
  rw [gridBand_card h0 huv hv,Nat.cast_sub (Nat.ceil_mono (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg M)))]
  have hu0 := mul_nonneg (Nat.cast_nonneg M : (0:ℝ)≤_) h0
  have hv0 := mul_nonneg (Nat.cast_nonneg M : (0:ℝ)≤_) (h0.trans huv)
  rw [abs_le]
  constructor <;> linarith [Nat.ceil_lt_add_one hu0,Nat.ceil_lt_add_one hv0,
    Nat.le_ceil ((M:ℝ)*u),Nat.le_ceil ((M:ℝ)*v)]

/-- In a cell with chart mass ≤ m/(Jk), densitySlope≥1/4 on the strong half
bounds the ordinary cell population from above, while min(1,slope) bounds
the true integral from below.  The same estimate includes the partial tail. -/
theorem grid_cell_payment {u v k m J : ℝ} (hu : 1/2≤u) (huv : u≤v) (hv : v≤1)
    (hk : 0<k) (hm : 1≤m) (hJ : 8≤J) (hkM : k≤(M:ℝ))
    (hcell : chartPrim v-chartPrim u≤m/(J*k)) :
    let μ := ((gridBand M u v).card:ℝ)*(k/(M:ℝ))
    let c := m/J
    k*(∫ t in u..v, density t) - (Real.sqrt m + 2) ≤ min μ (⌊c⌋₊:ℝ)-Real.sqrt μ := by
  let μ := ((gridBand M u v).card:ℝ)*(k/(M:ℝ))
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have hJ' : 0<J := by linarith
  have hfit := gridBand_error (M:=M) (by linarith : 0≤u) huv hv
  let Z := ((gridBand M u v).card:ℝ)
  change |Z - (M:ℝ)*(v-u)|≤1 at hfit
  have hzfit := (abs_le.mp hfit)
  have lo : k*(v-u)-1≤μ := by
    change _≤Z*(k/(M:ℝ))
    rw [←mul_div_assoc,le_div_iff₀ hM]
    nlinarith [mul_le_mul_of_nonneg_right hzfit.1 hk.le]
  have hi : μ≤k*(v-u)+k/(M:ℝ) := by
    change Z*(k/(M:ℝ))≤_
    rw [←mul_div_assoc,add_div',div_le_div_iff_of_pos_right hM]
    nlinarith [mul_le_mul_of_nonneg_right hzfit.2 hk.le]
    exact hM.ne'
  have hwidth := (chartPrim_advance hu huv hv).1.trans hcell
  have hw : k*(v-u)≤4*m/J := by
    rw [le_div_iff₀ (mul_pos hJ' hk)] at hwidth
    rw [le_div_iff₀ hJ']
    linarith
  have hI := continuous_density.intervalIntegrable (μ:=volume) u v
  have hIs := continuous_densitySlope.intervalIntegrable (μ:=volume) u v
  have h1 := intervalIntegral.integral_mono_on (g:=fun _:ℝ => (1:ℝ)) huv hI
    intervalIntegral.intervalIntegrable_const (fun t _ => min_le_left _ _)
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h1
  have h2 := intervalIntegral.integral_mono_on huv hI hIs (fun t _ => min_le_right _ _)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (continuous_densitySlope.intervalIntegrable (μ:=volume) (1/2) u) hIs
  change chartPrim u+(∫ x in u..v, densitySlope x)=chartPrim v at hsum
  have h2' : k*(∫ t in u..v, density t)≤m/J := by
    have hs : (∫ t in u..v, density t)≤m/(J*k) := by linarith
    rw [le_div_iff₀ (mul_pos hJ' hk)] at hs
    rw [le_div_iff₀ hJ']
    linarith
  have hmin : k*(∫ t in u..v, density t)-1≤min μ (⌊m/J⌋₊:ℝ) := by
    apply le_min
    · linarith [mul_le_mul_of_nonneg_left h1 hk.le]
    · linarith [Nat.lt_floor_add_one (m/J)]
  have hμ : μ≤m+1 := by
    have hhalf : 4*m/J≤m/2 := (div_le_iff₀ hJ').mpr (by nlinarith [mul_le_mul_of_nonneg_right hJ (by linarith : 0≤m)])
    linarith [(div_le_one hM).mpr hkM]
  have hsqrt : Real.sqrt μ≤Real.sqrt m+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt (by linarith : 0≤m),Real.sqrt_nonneg m]⟩
  change _≤min μ _-Real.sqrt μ
  linarith

end Erdos670.R5Clipped
