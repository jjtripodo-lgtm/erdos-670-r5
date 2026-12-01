import R5CappedTranslation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Joint translated-Sidon thinning.  The finite translate is literal in a
finite additive group; no independence is assumed between chart bins. -/
namespace Erdos670.R5Clipped
open Finset

section Covariance
variable {τ α : Type*}

/-- An all-finite covariance estimate. Indicators need only be idempotent,
have common occupancy p, and have nonpositive off-diagonal covariance. -/
theorem bin_variance_of_incidence (T : Finset τ) (I : Finset α)
    (f : α → τ → ℝ) (p : ℝ)
    (hfirst : ∀ i ∈ I, ∑ t ∈ T, f i t = (T.card:ℝ)*p)
    (hid : ∀ i ∈ I, ∀ t ∈ T, f i t*f i t=f i t)
    (hoff : ∀ i ∈ I, ∀ j ∈ I, i≠j → ∑ t ∈ T, f i t*f j t ≤ (T.card:ℝ)*p^2) :
    ∑ t ∈ T, ((∑ i ∈ I, f i t)-(I.card:ℝ)*p)^2 ≤ (T.card:ℝ)*((I.card:ℝ)*p) := by
  classical
  have hcov (i j : α) (hi : i∈I) (hj : j∈I) :
      (∑ t ∈ T, (f i t-p)*(f j t-p)) ≤ if i=j then (T.card:ℝ)*p else 0 := by
    have he : (∑ t ∈ T, (f i t-p)*(f j t-p)) =
        (∑ t ∈ T, f i t*f j t) - (T.card:ℝ)*p^2 := by
      simp_rw [show ∀ t, (f i t-p)*(f j t-p) = f i t*f j t - f i t*p - f j t*p + p^2
        by intro t; ring]
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,hfirst i hi,
        hfirst j hj]
      simp [nsmul_eq_mul]
      ring
    rw [he]
    by_cases h : i=j
    · subst j
      rw [if_pos rfl, sum_congr rfl (fun t ht => hid i hi t ht), hfirst i hi]
      linarith [mul_nonneg (Nat.cast_nonneg T.card : (0:ℝ)≤_) (sq_nonneg p)]
    · rw [if_neg h]
      linarith [hoff i hi j hj h]
  have hex (t : τ) :
      ((∑ i ∈ I, f i t)-(I.card:ℝ)*p)^2 = ∑ i ∈ I, ∑ j ∈ I, (f i t-p)*(f j t-p) := by
    rw [←show ∑ i ∈ I, (f i t-p) = (∑ i ∈ I, f i t)-(I.card:ℝ)*p by
      simp [sum_sub_distrib,nsmul_eq_mul],pow_two,sum_mul]
    simp_rw [mul_sum]
  simp_rw [hex]
  rw [sum_comm (s:=T) (t:=I)]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ T, (f i t-p)*(f j t-p) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, if i=j then (T.card:ℝ)*p else 0 :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => hcov i j hi hj))
    _ = _ := by
      simp [Finset.sum_ite_eq, nsmul_eq_mul]
      ring
end Covariance

section Translates
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A literal point-count in a translate A+t, restricted to positions I. -/
def translatedCount (A I : Finset G) (t : G) : ℕ := (I.filter (fun x => x-t∈A)).card

private noncomputable def occ (A : Finset G) (x t : G) : ℝ := if x-t∈A then 1 else 0

omit [Fintype G] in
private theorem sum_occ (A I : Finset G) (t : G) :
    (∑ x ∈ I, occ A x t)=(translatedCount A I t:ℝ) := by
  unfold occ translatedCount
  exact Finset.sum_boole _ _

private theorem first_occ (A : Finset G) (x : G) : ∑ t, occ A x t = (A.card:ℝ) := by
  calc
    _ = ∑ a : G, if a∈A then (1:ℝ) else 0 :=
      (Equiv.subLeft x).sum_comp (fun a => if a∈A then (1:ℝ) else 0)
    _ = _ := by simp

/-- Expected occupancy, without replacing y−t by an unrelated random label. -/
theorem translated_first_moment (A I : Finset G) :
    (∑ t : G, (translatedCount A I t:ℝ))=(I.card:ℝ)*(A.card:ℝ) := by
  simp_rw [←sum_occ]
  rw [sum_comm]
  simp [first_occ,nsmul_eq_mul]

/-- The nonzero-difference injectivity hypothesis suffices: two distinct positions
belong to at most one common translate. Cyclic translation is a special case. -/
theorem translated_pair_count_le_one (A : Finset G)
    (huniq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≠ b → a-b=c-d → a=c)
    {x y : G} (hxy : x≠y) :
    ((univ : Finset G).filter (fun t => x-t∈A ∧ y-t∈A)).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro t u ht hu
  have ht' := (Finset.mem_filter.mp ht).2
  have hu' := (Finset.mem_filter.mp hu).2
  have h := huniq _ ht'.1 _ ht'.2 _ hu'.1 _ hu'.2 (fun h => hxy (sub_left_inj.mp h))
    (by abel : (x-t)-(y-t)=(x-u)-(y-u))
  exact sub_right_inj.mp h

/-- Finite variance bound for actual translates of a Sidon difference ruler.
The only density restriction is |G|≤|A|²; Singer M=k²−k+1 satisfies it. -/
theorem translated_bin_variance (A I : Finset G)
    (huniq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a≠b → a-b=c-d → a=c)
    (hd : Fintype.card G ≤ A.card^2) :
    let p := (A.card:ℝ)/(Fintype.card G:ℝ)
    ∑ t:G, ((translatedCount A I t:ℝ)-(I.card:ℝ)*p)^2 ≤ (Fintype.card G:ℝ)*((I.card:ℝ)*p) := by
  dsimp only
  have hM : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : (Fintype.card G:ℝ)≤(A.card:ℝ)^2 := by exact_mod_cast hd
  have hform := bin_variance_of_incidence (univ:Finset G) I (occ A)
    ((A.card:ℝ)/(Fintype.card G:ℝ))
  simp only [card_univ, sum_occ] at hform
  apply hform
  · intro i _
    rw [first_occ]
    field_simp
  · intro i _ t _
    simp [occ]
  · intro i _ j _ hij
    have h := translated_pair_count_le_one A huniq hij
    have hr : (∑ t:G, occ A i t*occ A j t)≤1 := by
      calc
        _ = ∑ t:G, if i-t∈A ∧ j-t∈A then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro t _
          by_cases hi : i-t∈A <;> by_cases hj : j-t∈A <;> simp [occ,hi,hj]
        _ = _ := Finset.sum_boole _ _
        _ ≤ 1 := by exact_mod_cast h
    apply hr.trans
    field_simp
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hk)]

/-- The source's full finite *common translation* estimate with actual counts:
the Singer property and cardinalities pay for every covariance.  Weak region,
strong bins, and their (possibly unequal) natural caps are arbitrary. -/
theorem exists_clipped_difference_translate {ι : Type*} (A weak : Finset G)
    (I : Finset ι) (bin : ι → Finset G) (cap : ι → ℕ)
    (huniq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a≠b → a-b=c-d → a=c)
    (hd : Fintype.card G ≤ A.card^2) :
    let p := (A.card:ℝ)/(Fintype.card G:ℝ)
    ∃ t:G, (weak.card:ℝ)*p +
      ∑ i ∈ I, (min ((bin i).card*p) (cap i:ℝ) - Real.sqrt ((bin i).card*p)) ≤
      (translatedCount A weak t:ℝ) +
        ∑ i ∈ I, (min (translatedCount A (bin i) t) (cap i):ℕ) := by
  dsimp only
  let p := (A.card:ℝ)/(Fintype.card G:ℝ)
  have hM : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨t,_,ht⟩ := exists_one_clipped_translation (univ:Finset G) univ_nonempty I
    (fun t => (translatedCount A weak t:ℝ)) (fun i t => (translatedCount A (bin i) t:ℝ))
    (fun i => ((bin i).card:ℝ)*p) (fun i => (cap i:ℝ)) ((weak.card:ℝ)*p)
    (by rw [translated_first_moment,card_univ]; dsimp [p]; field_simp; ring_nf; rfl)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hM.le))
    (fun i _ => by simpa only [card_univ] using translated_bin_variance A (bin i) huniq hd)
  exact ⟨t, by simpa only [Nat.cast_sum, Nat.cast_min, p] using ht⟩

end Translates
end Erdos670.R5Clipped
