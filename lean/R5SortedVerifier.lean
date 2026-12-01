import R5IntegerReadback
import Mathlib.Data.List.Chain
namespace Erdos670.R5Clipped
open Real
/-- The squared integers are sorted once. No root operations occur in this
local predicate; duplicate entries fail immediately. -/
def gridStep (Q a b:ℕ) : Prop := a<b ∧
  (Q:ℤ)^2<(a:ℤ)+b ∧ 4*(a:ℤ)*b<((a:ℤ)+b-(Q:ℤ)^2)^2
theorem gridStep_iff {Q a b:ℕ} :
    gridStep Q a b ↔ (Q:ℝ)<sqrt b-sqrt a := by
  constructor
  · rintro ⟨ord,g⟩
    have h:=radical_gap_iff_int.mpr g
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast ord.le)))] at h
    exact h
  · intro h
    have l: sqrt a<sqrt b:=by linarith [Nat.cast_nonneg Q (α:=ℝ)]
    have ord:a<b:=by exact_mod_cast (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg a (α:=ℝ))).mp l
    refine ⟨ord,radical_gap_iff_int.mp ?_⟩
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l.le)]
/-- Adjacent-gap verification on the sorted list is EXACTLY all-pairs
verification. A positive gap cannot be lost by composing ordered advances. -/
theorem sorted_grid_chain_iff_all (Q:ℕ) (l:List ℕ) :
    l.IsChain (gridStep Q) ↔ l.Pairwise (gridStep Q) := by
  letI : Trans (gridStep Q) (gridStep Q) (gridStep Q):=⟨fun a b=>gridStep_iff.mpr
    (by linarith [gridStep_iff.mp a,gridStep_iff.mp b,Nat.cast_nonneg Q (α:=ℝ)])⟩
  exact List.isChain_iff_pairwise
end Erdos670.R5Clipped
