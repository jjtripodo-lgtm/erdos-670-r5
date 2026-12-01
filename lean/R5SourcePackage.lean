import R5WeakSurvivors

/-! Genuine common prime-power source. Independently choosing a new ruler for
each bin or for each tested weak pair would destroy the conclusion. -/
namespace Erdos670.R5Clipped
open Finset

/-- One Singer ruler, one actual shift per bin profile, and ALL surviving weak
rank comparisons for that VERY shift. The finite error is 45 k^(-3/100).
The onset k≥2^100 is only for this arithmetic estimate, not the R5 theorem. -/
theorem exists_shaped_source_with_ranks {q : ℕ} (hq : IsPrimePow q) (hbig : 2^100≤q+1) :
    let M : ℕ := q^2+q+1
    letI : NeZero M := ⟨by omega⟩
    let a := ((q:ℝ)+1)^((100:ℝ)⁻¹)
    let θ := ((q:ℝ)+1)/(M:ℝ)
    ∃ A : Finset (ZMod M), A.card=q+1 ∧
      ∀ (weak : Finset (ZMod M)) (L : ℕ) (bin : Fin L → Finset (ZMod M))
          (cap : Fin L → ℕ),
      ∃ t : ZMod M,
        ((weak.card:ℝ)*θ+∑ i, (min ((bin i).card*θ) (cap i:ℝ)-Real.sqrt ((bin i).card*θ))
          ≤ (translatedCount A weak t:ℝ)+∑ i, (min (translatedCount A (bin i) t) (cap i):ℕ)) ∧
        ((shortLower (ordinary A t) ⌊a^80⌋₊).card ≤ ⌊a^80⌋₊) ∧
        ∀ (cut x y : ℕ), x∈weakRows A t cut ⌊a^80⌋₊ → y∈weakRows A t cut ⌊a^80⌋₊ → x<y →
          let d : ℝ := (y-x:ℕ)
          let r : ℝ := ((weakRows A t cut ⌊a^80⌋₊).filter (fun u => x≤u ∧ u<y)).card
          (⌊a⌋₊:ℝ)^2*|r^2/d-θ^2*d|≤45/a^3 := by
  dsimp only
  letI : NeZero (q^2+q+1) := ⟨by omega⟩
  obtain ⟨A,hA,hu,hprof⟩ := primepow_clipped_source hq
  let a := ((q:ℝ)+1)^((100:ℝ)⁻¹)
  have ha0 : 0≤a := Real.rpow_nonneg (by positivity) _
  have hak : a^100=(q:ℝ)+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hq' : (2:ℝ)^100≤(q:ℝ)+1 := by exact_mod_cast hbig
  have ha : 2≤a := le_of_pow_le_pow_left₀ (n:=100) (by decide) ha0 (by rwa [hak])
  have hasq : a^200=((q:ℝ)+1)^2 := by rw [←hak]; ring
  have hcard : a^100=(A.card:ℝ) := by rw [hA,Nat.cast_add,Nat.cast_one,hak]
  have hlo : a^200≤2*((q^2+q+1:ℕ):ℝ) := by
    rw [hasq]
    push_cast
    nlinarith only [sq_nonneg (q:ℝ)]
  have hhi : ((q^2+q+1:ℕ):ℝ)≤a^200 := by
    rw [hasq]
    push_cast
    nlinarith only [Nat.cast_nonneg q (α:=ℝ)]
  refine ⟨A,hA,?_⟩
  intro weak L bin cap
  obtain ⟨t,ht⟩ := hprof weak L bin cap
  refine ⟨t,ht,shortLower_card _ _ (fun _ h₁ _ h₂ _ h₃ _ h₄ h₅ h₆ h₇ =>
    (ordinary_diff_inj A t hu h₁ h₂ h₃ h₄ h₅ h₆ h₇).1),?_⟩
  intro cut x y hx hy hxy
  have ht' := actual_weak_rank A t cut hu ha hcard hlo hhi hx hy hxy
  simpa only [hA,Nat.cast_add,Nat.cast_one] using ht'

end Erdos670.R5Clipped
