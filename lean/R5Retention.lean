import R5GridCounts

/-! The continuum mass paid on the actual discrete chart grid, not merely a
lower integral unrelated to a common Singer population. -/
namespace Erdos670.R5Clipped
open Finset MeasureTheory intervalIntegral

theorem gridBand_disjoint {M : ℕ} [NeZero M] {a b c d : ℝ} (h : b≤c) :
    Disjoint (gridBand M a b) (gridBand M c d) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h1 := (mem_filter.mp hx).2.2
  have h2 := (mem_filter.mp hy).2.1
  linarith

/-- Sum all cells, including the short terminal one, against the actual grid.
The weak half gets its full expected contribution, with no rounding loss:
ceil(M/2)≥M/2. -/
theorem complete_grid_payment {M L : ℕ} [NeZero M] (a : ℕ→ℝ) (az : a 0=1/2) (aL : a L=1)
    (am : Monotone a) (ar : ∀ i, 1/2≤a i ∧ a i≤1)
    {k m J:ℝ} (hk : 0<k) (hm : 1≤m) (hJ : 8≤J) (hkM : k≤(M:ℝ))
    (hcell : ∀ i<L, chartPrim (a (i+1))-chartPrim (a i)≤m/(J*k)) :
    let θ := k/(M:ℝ)
    let μ := fun i:ℕ => ((gridBand M (a i) (a (i+1))).card:ℝ)*θ
    k*(19789597239/20000000000)-(L:ℝ)*(Real.sqrt m+2) ≤
      ((gridBand M 0 (1/2)).card:ℝ)*θ+
        ∑ i : Fin L, (min (μ i) (⌊m/J⌋₊:ℝ)-Real.sqrt (μ i)) := by
  dsimp only
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have hc (i:ℕ) (hi : i<L) := grid_cell_payment (M:=M) (ar i).1 (am (Nat.le_succ i))
    (ar (i+1)).2 hk hm hJ hkM (hcell i hi)
  have hs := sum_le_sum (s:=range L) (fun i hi => hc i (mem_range.mp hi))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum] at hs
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ =>
    continuous_density.intervalIntegrable (μ:=volume) (a i) (a (i+1))),az,aL] at hs
  have hw : (M:ℝ)/2≤((gridBand M 0 (1/2)).card:ℝ) := by
    rw [gridBand_card (by norm_num) (by norm_num) (by norm_num)]
    norm_num
    simpa only [mul_one_div] using Nat.le_ceil ((M:ℝ)*(1/2))
  have hw' := mul_le_mul_of_nonneg_right hw (div_nonneg hk.le hM.le)
  have hcancel : (M:ℝ)/2*(k/(M:ℝ))=k/2 := by field_simp
  rw [hcancel] at hw'
  let F := fun i:ℕ => min (((gridBand M (a i) (a (i+1))).card:ℝ)*(k/M)) (⌊m/J⌋₊:ℝ) - Real.sqrt (((gridBand M (a i) (a (i+1))).card:ℝ)*(k/M))
  change _ ≤ _ + (∑ i:Fin L, F i)
  rw [Fin.sum_univ_eq_sum_range F]
  dsimp only [F]
  rw [sum_sub_distrib]
  linarith [mul_le_mul_of_nonneg_left chart_mass_lower hk.le]

/-- Rounding and all finite-population errors fit inside the true seven-secant
mass margin.  The condition a≥10^18 is deliberately coarse, and has nothing
to do with a final all-n onset. -/
theorem retention_margin {a k m T L N : ℝ}
    (ha : 10^18≤a) (hk : k=a^100) (hm : a/2≤m) (hma : m≤a)
    (hT : T≤a^80) (hL : L≤10000*k/m+1)
    (hpay : k*(19789597239/20000000000)-L*(Real.sqrt m+2) ≤ N+T) :
    (9894/10000)*k ≤ N := by
  have ha0 : 0<a := by linarith
  have hm0 : 0<m := by linarith
  have hk0 : 0<k := hk ▸ pow_pos ha0 _
  have hpow {n v:ℕ} (hn : n≤v) : a^n≤a^v := pow_le_pow_right₀ (by linarith) hn
  have hs2 := Real.sq_sqrt hm0.le
  have hs0 := Real.sqrt_nonneg m
  have hs : 500000000≤Real.sqrt m := by nlinarith
  have hs' : Real.sqrt m+2≤m/499999990 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hs0]
  have factor := mul_le_mul hL hs' (by positivity) (by positivity)
  have hnorm : (10000*k/m+1)*(m/499999990)=10000*k/499999990+m/499999990 := by field_simp
  rw [hnorm] at factor
  have hae : a^80≤k/10^15 := by
    have ht : (10:ℝ)^15≤a^20 := by
      have h := hpow (n:=1) (v:=20) (by decide)
      norm_num at h
      linarith
    have H := mul_le_mul_of_nonneg_left ht (pow_nonneg ha0.le 80)
    rw [hk]
    nlinarith only [H]
  have hmle : m≤a^80 := hma.trans (by simpa only [pow_one] using hpow (n:=1) (v:=80) (by decide))
  linarith

end Erdos670.R5Clipped
