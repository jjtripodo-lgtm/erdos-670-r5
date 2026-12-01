import DiameterConstruction.Singer
import R5DifferenceSetClipping

/-! Interface to Ho Boon Suan's existing cyclic Singer construction. -/
namespace Erdos670.R5Clipped
open Finset
open DiameterConstruction

theorem SingerDiffSet_diff_inj {M k : ℕ} [NeZero M] (D : SingerDiffSet M k)
    {a b c d : ZMod M} (ha : a∈D.carrier) (hb : b∈D.carrier)
    (hc : c∈D.carrier) (hd : d∈D.carrier) (hne : a≠b) (he : a-b=c-d) : a=c := by
  have h := D.diff_unique (a-b) (sub_ne_zero.mpr hne)
  have e : (a,b)=(c,d) := h.unique ⟨ha,hb,rfl⟩ ⟨hc,hd,he.symm⟩
  exact congrArg Prod.fst e

/-- For every prime power, not conditional on an unknown Sidon source.
The actual ZMod ruler is chosen once, BEFORE any bins, caps, or weak region.
Per profile there is one common translation for the whole profile. -/
theorem primepow_clipped_source {q : ℕ} (hq : IsPrimePow q) :
    let M := q^2+q+1
    letI : NeZero M := ⟨by omega⟩
    ∃ A : Finset (ZMod M), A.card=q+1 ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a≠b → a-b=c-d → a=c) ∧
      ∀ (weak : Finset (ZMod M)) (L : ℕ) (bin : Fin L → Finset (ZMod M))
          (cap : Fin L → ℕ),
        let p := ((q:ℝ)+1)/(M:ℝ)
        ∃ t:ZMod M, (weak.card:ℝ)*p +
          ∑ i, (min ((bin i).card*p) (cap i:ℝ)-Real.sqrt ((bin i).card*p)) ≤
          (translatedCount A weak t:ℝ) + ∑ i, (min (translatedCount A (bin i) t) (cap i):ℕ) := by
  dsimp only
  letI : NeZero (q^2+q+1) := ⟨by omega⟩
  obtain ⟨D⟩ := singer_exists hq
  have huniq : ∀ a ∈ D.carrier, ∀ b ∈ D.carrier, ∀ c ∈ D.carrier, ∀ d ∈ D.carrier,
      a≠b → a-b=c-d → a=c := fun _ ha _ hb _ hc _ hd => SingerDiffSet_diff_inj D ha hb hc hd
  refine ⟨D.carrier,D.card_eq,huniq,?_⟩
  intro weak L bin cap
  have hd : Fintype.card (ZMod (q^2+q+1))≤D.carrier.card^2 := by
    rw [ZMod.card,D.card_eq]
    nlinarith
  have h := exists_clipped_difference_translate D.carrier weak univ bin cap huniq hd
  simpa only [D.card_eq,ZMod.card,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using h

end Erdos670.R5Clipped
