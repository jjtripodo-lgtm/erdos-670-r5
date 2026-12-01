import R5OriginalEdges
namespace Erdos670.R5Clipped
open Set Real Filter

/-- The concrete Euclidean endpoint at each sufficiently large prime power.
No chart, ruler, key, distance or physical input remains as a hypothesis. -/
theorem r5_at_prime_power {q:ℕ} (hq:IsPrimePow q) (big:(10^18)^100≤q+1) :
    ∃ A:Finset (EuclideanSpace ℝ (Fin 5)),
      9894/10000*((q:ℝ)+1)≤(A.card:ℝ) ∧
      Metric.diam (A:Set (EuclideanSpace ℝ (Fin 5)))≤83614/100000*((q:ℝ)+1)^2 ∧
      (∀ a∈A,∀ b∈A,a≠b→1<dist a b) ∧
      (∀ a∈A,∀ b∈A,∀ c∈A,∀ e∈A,a≠b→c≠e→s(a,b)≠s(c,e)→1≤|dist a b-dist c e|) := by
  let M:ℕ:=q^2+q+1
  let k:ℝ:=(q:ℝ)+1
  let α:=k^((100:ℝ)⁻¹)
  let m:=⌊α⌋₊
  let T:=⌊α^80⌋₊
  obtain ⟨B,⟨R⟩⟩:=genuine_register hq big
  change ScaleBudget α k M m T at B
  change TrueRegister M m T k α at R
  obtain ⟨ll,lc,fl,fc,fg⟩:=live_profile_separation B
  have hD : 0≤83614/100000*k^2 := by positivity
  obtain ⟨A,card,diam,dist,gap⟩:=physical5_to_unordered_metric (k^2) cR cP cC ch cLam
    (fun i=>cΘ (R.leftT i)) R.xpos (fun j=>cΘ (R.rightT j)) (fun j=>rowHeight ((m:ℝ)/k) (R.rightT j) (R.startW j))
    R.ekey (locDomain M T) (mixDomain k m) (localValue k M m) (crossValue k m) (1/10^6) (83614/100000*k^2) hD
    (fun _ _ _ _ => R.globally_unique_key) (fun i j h => (R.every_actual_edge B h).1)
    (fun i j h => (R.every_actual_edge B h).2)
    (fun i j h => by
      have g := (R.every_actual_edge B h).1
      rw [R.ekey_mk]
      cases e:R.code i j with
      | inl d => rw [e] at g;exact ll d g
      | inr c => rw [e] at g;exact lc c g)
    fl fc fg
  refine ⟨A,?_,diam,dist,gap⟩
  rw [card,Nat.cast_add]
  exact R.mass

/-- Arbitrarily many points in FIXED R⁵ with every unordered length gap at
least one and diameter strictly below 0.855 times the square of the ACTUAL
cardinality. This does not require an all-cardinality prime gap theorem. -/
theorem r5_arbitrarily_large (N:ℕ) :
    ∃ A:Finset (EuclideanSpace ℝ (Fin 5)), N≤A.card ∧
      Metric.diam (A:Set (EuclideanSpace ℝ (Fin 5)))<855/1000*(A.card:ℝ)^2 ∧
      (∀ a∈A,∀ b∈A,a≠b→1<dist a b) ∧
      (∀ a∈A,∀ b∈A,∀ c∈A,∀ e∈A,a≠b→c≠e→s(a,b)≠s(c,e)→1≤|dist a b-dist c e|) := by
  obtain ⟨q,hq,hp⟩:=Nat.exists_infinite_primes (max (2*N) ((10^18)^100))
  have big : (10^18)^100≤q+1 := (le_max_right _ _).trans (hq.trans (Nat.le_succ q))
  obtain ⟨A,ct,hd,dd,gap⟩:=r5_at_prime_power hp.isPrimePow big
  have hn : 2*N≤q := (le_max_left _ _).trans hq
  have hnr : 2*(N:ℝ)≤(q:ℝ) := by exact_mod_cast hn
  have hN : N≤A.card := by exact_mod_cast (show (N:ℝ)≤(A.card:ℝ) by linarith [Nat.cast_nonneg N (α:=ℝ)])
  have pos : 0<(q:ℝ)+1 := by positivity
  have ps:=pow_le_pow_left₀ (show 0≤9894/10000*((q:ℝ)+1) by positivity) ct 2
  refine ⟨A,hN,?_,dd,gap⟩
  nlinarith only [hd,ps,sq_pos_of_pos pos]

/-- Genuine negation of the pinned Formal Conjectures statement with its
exact predicate unfolded, not the historically ambiguous dimension-free form. -/
theorem not_erdos_670_unfolded :
    ¬ ∀ d:ℕ, 1≤d → ∀ ε>(0:ℝ), ∀ᶠ n:ℕ in atTop,
      ∀ A:Finset (EuclideanSpace ℝ (Fin d)), A.card=n →
        (∀ a∈A,∀ b∈A,∀ c∈A,∀ e∈A,a≠b→c≠e→s(a,b)≠s(c,e)→1≤|dist a b-dist c e|) →
        (1-ε)*(n:ℝ)^2≤Metric.diam (A:Set (EuclideanSpace ℝ (Fin d))) := by
  intro h
  obtain ⟨N,H⟩:=eventually_atTop.mp (h 5 (by decide) (1/10) (by norm_num))
  obtain ⟨A,hN,hd,_,gap⟩:=r5_arbitrarily_large (max N 1)
  have lower:=H A.card ((le_max_left _ _).trans hN) A rfl gap
  nlinarith only [hd,lower,sq_nonneg (A.card:ℝ)]

end Erdos670.R5Clipped
