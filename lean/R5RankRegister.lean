import Std

/-! Discrete strong-row scheduler for CED #243, with signed row starts.
The chart anchor can be negative: row starts are integers, not naturals.
No replacement definition of a Euclidean separated configuration is used. -/
namespace Erdos670.R5Clipped

/-- Every C-th step strictly advances a sorted bin.  Iterating the actual step
handles half-open end bins and a nondivisible rank stride. -/
theorem rank_bins_advance {N cap : Nat} {B : Nat → Nat}
    (hcap : ∀ i, i + cap < N → B i < B (i+cap))
    (q i : Nat) (hi : i+q*cap < N) : B i + q ≤ B (i+q*cap) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at hi ⊢
    have heq : i + (q*cap+cap) = i+q*cap+cap := by omega
    rw [heq] at hi ⊢
    have h0 := ih (by omega)
    have h1 := hcap (i+q*cap) hi
    omega

/-- Exactly the capacity floor used by the source. The last partial bin is
not granted an extra occupant. -/
theorem clipped_rank_stride {N J m : Nat} (_hJ : 0 < J) {B : Nat → Nat}
    (hmono : ∀ a b, a ≤ b → b < N → B a ≤ B b)
    (hcap : ∀ i, i + m/J < N → B i < B (i+m/J))
    (i : Nat) (hi : i+m < N) : B i + J ≤ B (i+m) := by
  have hprod : J*(m/J) ≤ m := by simpa [Nat.mul_comm] using Nat.div_mul_le_self m J
  exact Nat.le_trans (rank_bins_advance hcap J i (by omega)) (hmono _ _ (by omega) hi)

/-- All row starts, not only adjacent rows in a residue class. -/
theorem same_residue_advance {N m : Nat} (hm : 0 < m) (Z : Nat → Int)
    (width : Int) (hw : 0 ≤ width)
    (step : ∀ i, i+m<N → Z i + width < Z (i+m))
    {i q : Nat} (hq : 0<q) (hi : i+q*m<N) : Z i + width < Z (i+q*m) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [Nat.succ_mul] at hi ⊢
    have heq : i+(q*m+m) = (i+q*m)+m := by omega
    rw [heq] at hi ⊢
    have h := step (i+q*m) hi
    cases q with
    | zero => simpa using h
    | succ q =>
      have h' := ih (by omega) (by omega)
      omega

/-- The residue scheduler gives one globally injective integer key for every
actual weak-column/strong-row pair, even with arbitrarily negative row starts.
The additive width is the largest physically used column displacement. -/
theorem strong_row_key_injective {N K m : Nat} (hm : 0<m) (Z : Nat → Int)
    (residue : ∀ j, j<N → Z j % (m:Int) = (j:Int) % (m:Int))
    (step : ∀ j, j+m<N → Z j + (m:Int)*(K-1:Nat) < Z (j+m))
    {i j s t : Nat} (hi : i<N) (hj : j<N) (hs : s<K) (ht : t<K)
    (key : Z i + (m:Int)*s = Z j + (m:Int)*t) : i=j ∧ s=t := by
  have hm' : 0 < (m:Int) := by omega
  have hijres := congrArg (fun z : Int => z % (m:Int)) key
  simp [Int.add_emod, residue i hi, residue j hj] at hijres
  have same : i % m = j % m := by omega
  have widthpos : 0 ≤ (m:Int)*(K-1:Nat) := by
    exact Int.mul_nonneg (by omega) (by omega)
  have less {u v a b : Nat} (huv : u<v) (hv : v<N) (has : a<K)
      (hres : u%m=v%m) (hk : Z u+(m:Int)*a=Z v+(m:Int)*b) : False := by
    have x := Nat.mod_add_div u m
    have y := Nat.mod_add_div v m
    have huv' : u/m < v/m := by
      by_cases hn : v/m≤u/m
      · have hmul := Nat.mul_le_mul_left m hn
        omega
      · omega
    let q := v/m-u/m
    have hq : 0<q := by dsimp [q]; omega
    have hdiv : v/m = u/m+q := by dsimp [q]; omega
    have hv' : v=u+q*m := by
      rw [hdiv, Nat.mul_add] at y
      rw [Nat.mul_comm m q] at y
      omega
    have hs' := same_residue_advance hm Z _ widthpos step hq (by omega : u+q*m<N)
    rw [←hv'] at hs'
    have hma : (m:Int)*(a:Int) ≤ (m:Int)*(K-1:Nat) := by
      exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hmb : 0≤(m:Int)*(b:Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  have ij : i=j := by
    apply Nat.le_antisymm
    · by_cases h : j<i
      · exact False.elim (less h hi ht same.symm key.symm)
      · omega
    · by_cases h : i<j
      · exact False.elim (less h hj hs same key)
      · omega
  subst j
  have e : (m:Int)*(s:Int)=(m:Int)*(t:Int) := by omega
  have st := Int.eq_of_mul_eq_mul_left (show (m:Int)≠0 by omega) e
  omega

end Erdos670.R5Clipped
