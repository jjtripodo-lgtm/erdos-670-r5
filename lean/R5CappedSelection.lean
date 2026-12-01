import R5DifferenceSetClipping

/-! A retained family of *actual* sites, not just an expectation of a statistic.
Clipped strong bins must be disjoint and must not meet the ordinary weak half. -/
namespace Erdos670.R5Clipped
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem realize_capped_profile (I : Finset ι) (W : Finset α) (bins : ι → Finset α)
    (cap : ι → ℕ) (hdis : (I:Set ι).PairwiseDisjoint bins)
    (hw : ∀ i∈I, Disjoint W (bins i)) :
    ∃ (S : Finset α) (kept : ι → Finset α),
      S=W ∪ I.biUnion kept ∧ W⊆S ∧
      (∀ i∈I, kept i⊆bins i ∧ (kept i).card=min (bins i).card (cap i)) ∧
      (∀ i∈I, S∩bins i=kept i) ∧ S.card=W.card+∑ i∈I, min (bins i).card (cap i) := by
  classical
  choose kept hsub hcard using (fun i : ι =>
    Finset.exists_subset_card_eq (s:=bins i) (min_le_left (bins i).card (cap i)))
  let U := I.biUnion kept
  have hk : (I:Set ι).PairwiseDisjoint kept :=
    fun i hi j hj hne => (hdis hi hj hne).mono (hsub i) (hsub j)
  have hWU : Disjoint W U := by
    apply Finset.disjoint_left.mpr
    intro a ha hU
    obtain ⟨i,hi,hai⟩ := mem_biUnion.mp hU
    exact Finset.disjoint_left.mp (hw i hi) ha (hsub i hai)
  refine ⟨W∪U,kept,rfl,subset_union_left,fun i _ => ⟨hsub i,hcard i⟩,?_,?_⟩
  · intro i hi
    ext a
    constructor
    · intro ha
      obtain ⟨hunion,hbi⟩ := mem_inter.mp ha
      rcases mem_union.mp hunion with hW|hU
      · exact False.elim (Finset.disjoint_left.mp (hw i hi) hW hbi)
      · obtain ⟨j,hj,haj⟩ := mem_biUnion.mp hU
        by_cases hij : i=j
        · subst j; exact haj
        · exact False.elim (Finset.disjoint_left.mp (hdis hi hj hij) hbi (hsub j haj))
    · intro h
      exact mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,hi,h⟩), hsub i h⟩
  · rw [card_union_of_disjoint hWU,show U.card=∑ i∈I, (kept i).card from card_biUnion hk]
    simp_rw [hcard]

end Erdos670.R5Clipped
