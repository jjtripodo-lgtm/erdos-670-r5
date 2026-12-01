import R5AnyDimensionGrid
import R5IntegerReadback
namespace Erdos670.R5Clipped
open Filter Real Set
/-- Fixed-dimensional violations at a coefficient <1, with the EXACT original
four-point unordered predicate, are equivalent to infinitely many polynomial-height
integer certificates at ONE fixed denominator, and at one rational coefficient <1. -/
theorem fixed_dimension_violations_iff_integer (d:ℕ) :
    (∃ c:ℝ, 0≤c ∧ c<1 ∧ ∃ᶠ n:ℕ in atTop,
      ∃ A:Finset (EuclideanSpace ℝ (Fin d)), A.card=n ∧
        Metric.diam (A:Set (EuclideanSpace ℝ (Fin d)))≤c*(n:ℝ)^2 ∧
        (∀ a∈A,∀ b∈A,∀ u∈A,∀ v∈A,a≠b→u≠v→s(a,b)≠s(u,v)→1≤|dist a b-dist u v|)) ↔
    ∃ Q:ℕ, 0<Q ∧ ∃ cap:ℚ, 0≤cap ∧ cap<1 ∧
      ∃ᶠ n:ℕ in atTop, Nonempty (BoundedIntegerWitness d n Q ((cap:ℝ)*(n:ℝ)^2)) := by
  constructor
  · rintro ⟨c,c₀,c₁,fre⟩
    obtain ⟨cap,lo,hi⟩:=exists_rat_btwn c₁
    obtain ⟨Q,Qpos,h⟩:=uniform_lattice_transfer (d:=d) c₀ lo
    exact ⟨Q,Qpos,cap,by exact_mod_cast (c₀.trans lo.le),by exact_mod_cast hi,
      (fre.and_eventually h).mono (fun n ⟨⟨A,ac,di,g⟩,go⟩=> (go A ac di g).elim (fun C=>C.integer_witness Qpos))⟩
  · rintro ⟨Q,hQ,cap,lo,hi,h⟩
    have cp:0≤(cap:ℝ):=by exact_mod_cast lo
    refine ⟨cap,cp,by exact_mod_cast hi,h.mono ?_⟩
    intro n ⟨Z⟩
    obtain ⟨C⟩:=Z.grid_cloud hQ (mul_nonneg cp (sq_nonneg _))
    exact ⟨C.points,C.card,C.diam,fun a ha b hb u hu v hv ab uv diff=>
      (C.gap a ha b hb u hu v hv ab uv diff).le⟩

/-- Definitional FC #670 fixed-d dimension signature with HasSeparatedDistances
unfolded, versus a single rational/integer certificate family. No requirement
that all individual distances were explicitly bounded away from zero in the input. -/
theorem fixed_dimension_fc_negative_iff_integer (d:ℕ) :
    (¬∀ ε>(0:ℝ), ∀ᶠ n:ℕ in atTop,
      ∀ A:Finset (EuclideanSpace ℝ (Fin d)), A.card=n →
      (∀ a∈A,∀ b∈A,∀ u∈A,∀ v∈A,a≠b→u≠v→s(a,b)≠s(u,v)→1≤|dist a b-dist u v|) →
      (1-ε)*(n:ℝ)^2≤Metric.diam (A:Set (EuclideanSpace ℝ (Fin d)))) ↔
    ∃ Q:ℕ, 0<Q ∧ ∃ cap:ℚ, 0≤cap ∧ cap<1 ∧
      ∃ᶠ n:ℕ in atTop, Nonempty (BoundedIntegerWitness d n Q ((cap:ℝ)*(n:ℝ)^2)) := by
  rw [←fixed_dimension_violations_iff_integer]
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨ε,ep,bad⟩:=h
    refine ⟨max 0 (1-ε),le_max_left ..,max_lt (by norm_num) (by linarith),?_⟩
    apply bad.mono
    intro n hn
    obtain ⟨A,c,g,vi⟩:=hn
    exact ⟨A,c,vi.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),g⟩
  · rintro ⟨c,c₀,c₁,fre⟩ h
    let ε:ℝ:=(1-c)/2
    have ep:0<ε:=by dsimp [ε];linarith
    obtain ⟨n,⟨⟨A,ac,di,g⟩,hw⟩,hN⟩:=((fre.and_eventually (h ε ep)).and_eventually (eventually_ge_atTop (1:ℕ))).exists
    have lower:=hw A ac g
    have ns:0<(n:ℝ)^2:=sq_pos_of_pos (by exact_mod_cast (show 0<n by omega))
    have up:=mul_lt_mul_of_pos_right (show c<1-ε by dsimp [ε];linarith) ns
    linarith
end Erdos670.R5Clipped
