import R5NativeSlack
namespace Erdos670.R5Clipped
open Real Set Finset
/-- Quantitative transport on the actual union of the two occupied profile domains. -/
theorem quantitative_key_gap (L C : Set ℤ) (f g : ℤ → ℝ) (τ ε : ℝ)
    (fl : ∀ u∈L, ∀ v∈L, u<v → τ+2*ε < f v-f u)
    (gc : ∀ u∈C, ∀ v∈C, u<v → τ+2*ε < g v-g u)
    (fg : ∀ u∈L, ∀ v∈C, τ+2*ε < g v-f u)
    {a b : ℤ ⊕ ℤ} (ha : Sum.elim (· ∈ L) (· ∈ C) a)
    (hb : Sum.elim (· ∈ L) (· ∈ C) b) (hn : a≠b) :
    τ+2*ε < |Sum.elim f g a - Sum.elim f g b| := by
  have one {X : Set ℤ} {F : ℤ → ℝ}
      (H : ∀ u∈X, ∀ v∈X, u<v → τ+2*ε<F v-F u) {u v : ℤ}
      (hu : u∈X) (hv : v∈X) (hne : u≠v) : τ+2*ε< |F u-F v| := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      exact (H u hu v hv h).trans_le (le_abs_self _)
    · exact (H v hv u hu h).trans_le (le_abs_self _)
  cases a with
  | inl u =>
    cases b with
    | inl v => exact one fl ha hb (fun h => hn (congrArg Sum.inl h))
    | inr v =>
      change τ+2*ε< |f u-g v|
      rw [abs_sub_comm]
      exact (fg u ha v hb).trans_le (le_abs_self _)
  | inr u =>
    cases b with
    | inl v => exact (fg v hb u ha).trans_le (le_abs_self _)
    | inr v => exact one gc ha hb (fun h => hn (congrArg Sum.inr h))


theorem all_native_point_bounds {M m T:ℕ} {k α:ℝ} (B:ScaleBudget α k M m T)
    (R:TrueRegister M m T k α) :
    (∀ i j:R.V, i≠j → 100097/100000<dist (R.V5 i) (R.V5 j) ∧ dist (R.V5 i) (R.V5 j)≤836137/1000000*k^2) ∧
    (∀ i j u v:R.V, i≠j → u≠v → s(i,j)≠s(u,v) →
      100097/100000< |dist (R.V5 i) (R.V5 j)-dist (R.V5 u) (R.V5 v)|) := by
  obtain ⟨L,C,LL,CC,LC⟩:=normalized_native_budgets B
  let S:=Sum.elim (localValue k M m) (crossValue k m)
  have he (i j:R.V) (hne:i≠j) := R.every_actual_edge B hne
  have mem (i j:R.V) (hne:i≠j) : Sum.elim (·∈locDomain M T) (·∈mixDomain k m) (R.ekey s(i,j)) := (he i j hne).1
  have close (i j:R.V) (hne:i≠j) : |dist (R.V5 i) (R.V5 j)-S (R.ekey s(i,j))|≤1/10^6 := (he i j hne).2
  constructor
  · intro i j hij
    have live : 100097/100000+1/10^6<S (R.ekey s(i,j)) ∧ S (R.ekey s(i,j))+1/10^6≤836137/1000000*k^2 := by
      have hh:=mem i j hij
      cases e:R.ekey s(i,j) with
      | inl d => rw [e] at hh; exact L d hh
      | inr c => rw [e] at hh; exact C c hh
    have cl:=abs_le.mp (close i j hij)
    constructor <;> linarith [live.1,live.2,cl.1,cl.2]
  · intro i j u v hij huv hpair
    have hn:R.ekey s(i,j)≠R.ekey s(u,v):=fun eq => hpair (R.globally_unique_key hij huv eq)
    have pay:=quantitative_key_gap _ _ _ _ (100097/100000) (1/10^6) LL CC LC (mem i j hij) (mem u v huv) hn
    change _< |S _-S _| at pay
    let a:=dist (R.V5 i) (R.V5 j)
    let b:=dist (R.V5 u) (R.V5 v)
    have l:=abs_sub_le (S (R.ekey s(i,j))) a (S (R.ekey s(u,v)))
    have r:=abs_sub_le a b (S (R.ekey s(u,v)))
    rw [abs_sub_comm (S (R.ekey s(i,j))) a] at l
    change 100097/100000< |a-b|
    have h1: |a-S (R.ekey s(i,j))|≤1/10^6:=close i j hij
    have h2: |b-S (R.ekey s(u,v))|≤1/10^6:=close u v huv
    linarith
end Erdos670.R5Clipped
