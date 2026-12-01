import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common-translation capped density, CED #243. All bins and the untrimmed
weak contribution use the *same* finite translation parameter. -/
namespace Erdos670.R5Clipped
open Finset
variable {τ ι : Type*}

theorem cap_loss_le_abs (x μ s : ℝ) :
    min μ s - min x s ≤ |x-μ| := by
  rcases le_total x s with hx | hx
  · rw [min_eq_left hx]
    have h := neg_abs_le (x-μ)
    linarith [min_le_left μ s]
  · rw [min_eq_right hx]
    linarith [min_le_right μ s, abs_nonneg (x-μ)]

/-- Summed, division-free variance-to-clipped-count conversion, including zero
mean, zero cap and an empty translation set. -/
theorem sum_clip_lower (T : Finset τ) (X : τ → ℝ) (μ s : ℝ)
    (hμ : 0 ≤ μ)
    (hv : ∑ t ∈ T, (X t-μ)^2 ≤ (T.card:ℝ)*μ) :
    (T.card:ℝ)*(min μ s - Real.sqrt μ) ≤ ∑ t ∈ T, min (X t) s := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun t => |X t-μ|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hM : 0 ≤ (T.card:ℝ) := Nat.cast_nonneg _
  have hb : (∑ t ∈ T, |X t-μ|)^2 ≤ ((T.card:ℝ)*Real.sqrt μ)^2 := by
    rw [mul_pow, Real.sq_sqrt hμ]
    calc
      _ ≤ (T.card:ℝ) * (∑ t ∈ T, (X t-μ)^2) := hcs
      _ ≤ (T.card:ℝ) * ((T.card:ℝ)*μ) := mul_le_mul_of_nonneg_left hv hM
      _ = _ := by ring
  have habs : ∑ t ∈ T, |X t-μ| ≤ (T.card:ℝ)*Real.sqrt μ :=
    le_of_sq_le_sq hb (mul_nonneg hM (Real.sqrt_nonneg _))
  have hp := Finset.sum_le_sum (s:=T) (fun t _ => cap_loss_le_abs (X t) μ s)
  rw [Finset.sum_sub_distrib] at hp
  simp only [sum_const, nsmul_eq_mul] at hp
  linarith

/-- The single selected translation works for the *sum* of all capped bin
occupancies plus the untrimmed weak count. No independent choice per bin. -/
theorem exists_one_clipped_translation (T : Finset τ) (hT : T.Nonempty)
    (I : Finset ι) (weak : τ → ℝ) (X : ι → τ → ℝ) (μ s : ι → ℝ)
    (w : ℝ) (hw : (T.card:ℝ)*w ≤ ∑ t ∈ T, weak t)
    (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (hv : ∀ i ∈ I, ∑ t ∈ T, (X i t-μ i)^2 ≤ (T.card:ℝ)*μ i) :
    ∃ t ∈ T, w + ∑ i ∈ I, (min (μ i) (s i)-Real.sqrt (μ i))
      ≤ weak t + ∑ i ∈ I, min (X i t) (s i) := by
  classical
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty hT h
  rw [Finset.sum_add_distrib, Finset.sum_comm (s:=T) (t:=I)] at hs
  simp only [sum_const, nsmul_eq_mul, mul_add, Finset.mul_sum] at hs
  have hz := Finset.sum_le_sum (s:=I) (fun i hi =>
    sum_clip_lower T (X i) (μ i) (s i) (hμ i hi) (hv i hi))
  linarith

end Erdos670.R5Clipped
