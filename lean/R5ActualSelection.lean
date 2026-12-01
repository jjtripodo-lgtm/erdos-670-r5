import R5SourcePackage
import R5CappedSelection

/-! Assemble one actual retained point-label set, preserving the same translation
and deleting only globally short-difference lower endpoints. -/
namespace Erdos670.R5Clipped
open Finset

theorem exists_actual_clipped_singer_family {q : ℕ} (hq : IsPrimePow q) (hbig : 2^100≤q+1) :
    let M : ℕ := q^2+q+1
    letI : NeZero M := ⟨by omega⟩
    let a := ((q:ℝ)+1)^((100:ℝ)⁻¹)
    let θ := ((q:ℝ)+1)/(M:ℝ)
    ∃ A : Finset (ZMod M), A.card=q+1 ∧
      ∀ (weak : Finset (ZMod M)) (L : ℕ) (bin : Fin L → Finset (ZMod M)) (cap : Fin L → ℕ),
        (Set.univ : Set (Fin L)).PairwiseDisjoint bin → (∀ i,Disjoint weak (bin i)) →
        ∃ (t:ZMod M) (kept : Finset (ZMod M)) (surv : Finset ℕ),
          (∀ x∈kept, x-t∈A) ∧
          (∀ x∈weak, x∈kept ↔ x-t∈A) ∧
          (∀ i, (kept∩bin i).card=min (translatedCount A (bin i) t) (cap i)) ∧
          surv=kept.image ZMod.val \ shortLower (ordinary A t) ⌊a^80⌋₊ ∧
          ((weak.card:ℝ)*θ+∑ i, (min ((bin i).card*θ) (cap i:ℝ)-Real.sqrt ((bin i).card*θ))
            ≤ (surv.card:ℝ)+(⌊a^80⌋₊:ℝ)) ∧
          (∀ u∈surv, ∀ v∈surv, u<v → ⌊a^80⌋₊<v-u) ∧
          ∀ (cut x y : ℕ), x∈weakRows A t cut ⌊a^80⌋₊ → y∈weakRows A t cut ⌊a^80⌋₊ → x<y →
            let d : ℝ := (y-x:ℕ)
            let r : ℝ := ((weakRows A t cut ⌊a^80⌋₊).filter (fun u => x≤u ∧ u<y)).card
            (⌊a⌋₊:ℝ)^2*|r^2/d-θ^2*d|≤45/a^3 := by
  dsimp only
  let M := q^2+q+1
  letI : NeZero M := ⟨by dsimp [M]; omega⟩
  let a := ((q:ℝ)+1)^((100:ℝ)⁻¹)
  let T := ⌊a^80⌋₊
  obtain ⟨A,hA,hall⟩ := exists_shaped_source_with_ranks hq hbig
  refine ⟨A,hA,?_⟩
  intro weak L bin cap hdis hw
  obtain ⟨t,hscore,hdel,hrank⟩ := hall weak L bin cap
  let W := weak.filter (fun u => u-t∈A)
  let B (i : Fin L) := (bin i).filter (fun u => u-t∈A)
  have hD : (↑(univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact (hdis (Set.mem_univ i) (Set.mem_univ j) hij).mono (filter_subset ..) (filter_subset ..)
  obtain ⟨S,F,hS,hW,hF,hint,hcard⟩ := realize_capped_profile univ W B cap hD
    (fun i _ => (hw i).mono (filter_subset ..) (filter_subset ..))
  let D := shortLower (ordinary A t) T
  let U := S.image ZMod.val \ D
  have hs (x) (hx : x∈S) : x-t∈A := by
    rw [hS] at hx
    rcases mem_union.mp hx with hw'|hb
    · exact (mem_filter.mp hw').2
    · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp ((hF i hi).1 hxi)).2
  have hreal {u : ℕ} (hu : u∈S.image ZMod.val) : u∈ordinary A t := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt v), by rw [ZMod.natCast_zmod_val]; exact hs v hv⟩
  refine ⟨t,S,U,hs,fun x hx => ⟨hs x,fun h => hW (mem_filter.mpr ⟨hx,h⟩)⟩,?_,rfl,?_,?_,hrank⟩
  · intro i
    have heq : S∩bin i=S∩B i := by
      ext x
      simp only [mem_inter,B,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2,hs x h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩
    rw [heq,hint i (mem_univ i),(hF i (mem_univ i)).2]
    rfl
  · have hI : (S.image ZMod.val).card=S.card :=
      card_image_of_injOn (fun x _ y _ h => ZMod.val_injective _ h)
    have hbound := card_le_card_sdiff_add_card (s:=S.image ZMod.val) (t:=D)
    rw [hI] at hbound
    change D.card≤T at hdel
    have hst : S.card≤U.card+T := hbound.trans (Nat.add_le_add_left hdel _)
    apply hscore.trans
    have hc : (translatedCount A weak t)+(∑ i, min (translatedCount A (bin i) t) (cap i))≤U.card+T := by
      rw [hcard] at hst
      exact hst
    have cast := Nat.cast_le (α:=ℝ).mpr hc
    simp only [Nat.cast_add] at cast
    exact cast
  · intro u hu v hv huv
    obtain ⟨huS,huD⟩ := mem_sdiff.mp hu
    obtain ⟨hvS,_⟩ := mem_sdiff.mp hv
    exact surviving_spacing (mem_sdiff.mpr ⟨hreal huS,huD⟩) (hreal hvS) huv

end Erdos670.R5Clipped
