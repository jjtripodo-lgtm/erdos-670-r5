import R5ExponentialGeometry
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.MetricSpace.Bounded

/-! Same unordered-pair and diameter conventions as FormalConjectures #670 at
2f91d251c07fbbaf9435166d47c11e884a08a6cf.  We expose its predicate BODY
rather than shadowing `Erdos670.HasSeparatedDistances` or assuming an upstream
conjecture.  The two finite occupied key domains are never replaced by all ℤ. -/
namespace Erdos670.R5Clipped
open Finset
noncomputable def physical5 {K N : ℕ} (scale R P C h l : ℝ)
    (weakAngle weakRank : Fin K → ℝ) (strongAngle strongHeight : Fin N → ℝ) :
    Fin K ⊕ Fin N → E5 :=
  Sum.elim (fun i => scale • weak5 R P C h l (weakAngle i) (weakRank i))
    (fun j => scale • strong5 R P (strongAngle j) (strongHeight j))

/-- Lower bound on the difference of two *true* lengths after paying both
physical error terms; applicable across unrelated local and cross bands as well. -/
theorem true_gap_of_profile {x y u v ε : ℝ} (hx : |x-u|≤ε) (hy : |y-v|≤ε)
    (h : 1+2*ε< |u-v|) : 1< |x-y| := by
  have h0 := abs_sub_le u x v
  have h1 := abs_sub_le x y v
  rw [abs_sub_comm u x] at h0
  linarith

private theorem key_gap (L C : Set ℤ) (f g : ℤ → ℝ) (ε : ℝ)
    (fl : ∀ u∈L, ∀ v∈L, u<v → 1+2*ε < f v-f u)
    (gc : ∀ u∈C, ∀ v∈C, u<v → 1+2*ε < g v-g u)
    (fg : ∀ u∈L, ∀ v∈C, 1+2*ε < g v-f u)
    {a b : ℤ ⊕ ℤ} (ha : Sum.elim (· ∈ L) (· ∈ C) a)
    (hb : Sum.elim (· ∈ L) (· ∈ C) b) (hn : a≠b) :
    1+2*ε < |Sum.elim f g a - Sum.elim f g b| := by
  have one {X : Set ℤ} {F : ℤ → ℝ}
      (H : ∀ u∈X, ∀ v∈X, u<v → 1+2*ε<F v-F u) {u v : ℤ}
      (hu : u∈X) (hv : v∈X) (hne : u≠v) : 1+2*ε< |F u-F v| := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      exact (H u hu v hv h).trans_le (le_abs_self _)
    · exact (H v hv u hu h).trans_le (le_abs_self _)
  cases a with
  | inl u =>
    cases b with
    | inl v => exact one fl ha hb (fun h => hn (congrArg Sum.inl h))
    | inr v =>
      change 1+2*ε< |f u-g v|
      rw [abs_sub_comm]
      exact (fg u ha v hb).trans_le (le_abs_self _)
  | inr u =>
    cases b with
    | inl v => exact (fg v hb u ha).trans_le (le_abs_self _)
    | inr v => exact one gc ha hb (fun h => hn (congrArg Sum.inr h))

/-- Finite bridge for the actual *five-dimensional placement*.  Closeness,
slope/band and extrema only need verification on occupied keys, not arbitrary
real matrices or irrelevant keys. Result gives the literal four-point
FormalConjectures predicate, in addition to (>1) nonzero distances. -/
theorem physical5_to_unordered_metric {K N : ℕ} (scale R P C h l : ℝ)
    (wA wX : Fin K → ℝ) (sA sZ : Fin N → ℝ)
    (key : Sym2 (Fin K ⊕ Fin N) → ℤ ⊕ ℤ) (L B : Set ℤ)
    (f g : ℤ → ℝ) (ε D : ℝ) (hD : 0≤D)
    (kinj : ∀ i j u v, i≠j → u≠v → key s(i,j)=key s(u,v) → s(i,j)=s(u,v))
    (huse : ∀ i j, i≠j → Sum.elim (· ∈ L) (· ∈ B) (key s(i,j)))
    (hfit : ∀ i j, i≠j →
      |dist (physical5 scale R P C h l wA wX sA sZ i) (physical5 scale R P C h l wA wX sA sZ j)
        - Sum.elim f g (key s(i,j))|≤ε)
    (hlive : ∀ i j, i≠j → 1+ε<Sum.elim f g (key s(i,j)) ∧ Sum.elim f g (key s(i,j))+ε≤D)
    (fl : ∀ u∈L, ∀ v∈L, u<v → 1+2*ε<f v-f u)
    (gb : ∀ u∈B, ∀ v∈B, u<v → 1+2*ε<g v-g u)
    (fg : ∀ u∈L, ∀ v∈B, 1+2*ε<g v-f u) :
    ∃ A : Finset E5, A.card=K+N ∧ Metric.diam (A:Set E5)≤D ∧
      (∀ a∈A, ∀ b∈A, a≠b → 1<dist a b) ∧
      (∀ a∈A, ∀ b∈A, ∀ c∈A, ∀ e∈A, a≠b → c≠e → s(a,b)≠s(c,e) → 1≤|dist a b-dist c e|) := by
  classical
  let V := physical5 scale R P C h l wA wX sA sZ
  let A := univ.image V
  have edge {i j} (hne : i≠j) : 1<dist (V i) (V j) ∧ dist (V i) (V j)≤D := by
    have he := abs_le.mp (hfit i j hne)
    have h := hlive i j hne
    change 1<dist (V i) (V j) ∧ dist (V i) (V j)≤D
    change -ε≤dist (V i) (V j)-_ ∧ dist (V i) (V j)-_≤ε at he
    constructor <;> linarith [he.1,he.2,h.1,h.2]
  have hinj : Function.Injective V := by
    intro i j he
    by_contra hn
    have hh := (edge hn).1
    rw [he,dist_self] at hh
    linarith
  refine ⟨A,?_,?_,?_,?_⟩
  · rw [show A.card=univ.card from card_image_of_injective _ hinj]
    simp
  · apply Metric.diam_le_of_forall_dist_le hD
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    by_cases hij : i=j
    · simpa [hij] using hD
    · exact (edge hij).2
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (edge (fun h => hne (congrArg V h))).1
  · intro x hx y hy u hu v hv hxy huv hpair
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hu
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    have hij : i≠j := fun h => hxy (congrArg V h)
    have hks : k≠s := fun h => huv (congrArg V h)
    have hn : key s(i,j) ≠ key s(k,s) := fun e =>
      hpair (congrArg (Sym2.map V) (kinj i j k s hij hks e))
    exact (true_gap_of_profile (hfit i j hij) (hfit k s hks)
      (key_gap L B f g ε fl gb fg (huse i j hij) (huse k s hks) hn)).le

end Erdos670.R5Clipped
