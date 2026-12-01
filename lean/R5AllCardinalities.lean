import R5PrimePowerWindows
import R5PrimePowerGeometry

namespace Erdos670.R5Clipped
open Filter Real Set

/-- Once a large prime power lands in the common density window, take an exact
n-subset of the already constructed actual Euclidean set. Do not rerank,
reassign row heights, or alter the metric after truncation. -/
theorem prescribe_card_from_window {n q:ℕ} (hq:IsPrimePow q) (big:(10^18)^100≤q+1)
    (hn:0<n) (lo:(n:ℝ)≤9894/10000*((q:ℝ)+1))
    (hi:(q:ℝ)+1≤10002/10000*((n:ℝ)/(9894/10000))) :
    ∃ A:Finset (EuclideanSpace ℝ (Fin 5)), A.card=n ∧
      Metric.diam (A:Set (EuclideanSpace ℝ (Fin 5)))<855/1000*(n:ℝ)^2 ∧
      (∀ a∈A,∀ b∈A,a≠b→1<dist a b) ∧
      (∀ a∈A,∀ b∈A,∀ c∈A,∀ e∈A,a≠b→c≠e→s(a,b)≠s(c,e)→1≤|dist a b-dist c e|) := by
  obtain ⟨S,ct,hd,d,g⟩:=r5_at_prime_power hq big
  have need:n≤S.card:=by exact_mod_cast lo.trans ct
  obtain ⟨A,asub,ac⟩:=Finset.exists_subset_card_eq need
  have ds := Metric.diam_mono (s:=(A:Set (EuclideanSpace ℝ (Fin 5)))) (t:=(S:Set (EuclideanSpace ℝ (Fin 5)))) asub S.finite_toSet.isBounded
  have hs:=pow_le_pow_left₀ (show 0≤(q:ℝ)+1 by positivity) hi 2
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨A,ac,?_,fun a ha b hb => d a (asub ha) b (asub hb),
    fun a ha b hb c hc e he => g a (asub ha) b (asub hb) c (asub hc) e (asub he)⟩
  nlinarith only [ds,hd,hs,sq_pos_of_pos hn']

/-- For every sufficiently large *prescribed* n there is an actual n-point set
in FIXED Euclidean R⁵, of diameter <.855 n², with all individual distances
>1 and every two distinct unordered non-diagonal lengths at least one apart.
No external uninstantiated prime-gap or physical-geometry hypothesis. -/
theorem r5_eventually_every_cardinality :
    ∀ᶠ n:ℕ in atTop, ∃ A:Finset (EuclideanSpace ℝ (Fin 5)), A.card=n ∧
      Metric.diam (A:Set (EuclideanSpace ℝ (Fin 5)))<855/1000*(n:ℝ)^2 ∧
      (∀ a∈A,∀ b∈A,a≠b→1<dist a b) ∧
      (∀ a∈A,∀ b∈A,∀ c∈A,∀ e∈A,a≠b→c≠e→s(a,b)≠s(c,e)→1≤|dist a b-dist c e|) := by
  filter_upwards [eventual_density_window,eventually_ge_atTop (1:ℕ)] with n hw hn
  obtain ⟨q,hq,big,lo,hi⟩:=hw
  exact prescribe_card_from_window hq big hn lo hi

end Erdos670.R5Clipped
