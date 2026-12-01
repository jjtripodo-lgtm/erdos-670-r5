import R5GridAudit
namespace Erdos670.R5Clipped
open Filter
/-- Public-facing statement; no hidden GridCloud in the conclusion. -/
theorem r5_public_grid_million :
    ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset (EuclideanSpace ℝ (Fin 5)),
        A.card = n ∧
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 5))) ≤
          (85369 / 100000 : ℝ) * (n : ℝ)^2 ∧
        (∀ v ∈ A, ∀ i : Fin 5, ∃ z : ℤ, (1000000 : ℝ) * v i = (z : ℝ)) ∧
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 < dist a b) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
          a ≠ b → c ≠ e → s(a,b) ≠ s(c,e) → 1 < |dist a b - dist c e|) := by
  filter_upwards [r5_eventually_grid_million] with n hn
  obtain ⟨C⟩ := hn
  refine ⟨C.points, C.card, C.diam, ?_, C.distinct, C.gap⟩
  intro v hv i
  obtain ⟨z, hz, _⟩ := C.lattice v hv i
  exact ⟨z, hz⟩

theorem r5_public_grid_27 :
    ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset (EuclideanSpace ℝ (Fin 5)),
        A.card = n ∧
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 5))) ≤
          (996 / 1000 : ℝ) * (n : ℝ)^2 ∧
        (∀ v ∈ A, ∀ i : Fin 5, ∃ z : ℤ, (27 : ℝ) * v i = (z : ℝ)) ∧
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 < dist a b) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
          a ≠ b → c ≠ e → s(a,b) ≠ s(c,e) → 1 < |dist a b - dist c e|) := by
  filter_upwards [r5_eventually_grid_27] with n hn
  obtain ⟨C⟩ := hn
  refine ⟨C.points, C.card, C.diam, ?_, C.distinct, C.gap⟩
  intro v hv i
  obtain ⟨z, hz, _⟩ := C.lattice v hv i
  exact ⟨z, hz⟩
end Erdos670.R5Clipped
#print axioms Erdos670.R5Clipped.r5_public_grid_million
#print axioms Erdos670.R5Clipped.r5_public_grid_27
