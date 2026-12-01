import R5ActualRegister
import R5MetricTransfer
namespace Erdos670.R5Clipped
open Finset
namespace TrueRegister
variable {M m T:ℕ} {k α:ℝ} (R:TrueRegister M m T k α)
abbrev V := Fin R.A.card ⊕ Fin R.B.card
noncomputable def label : R.V → ℕ := Sum.elim (fun i => rankAt R.A i) (fun j=> rankAt R.B j)
def mixedPair : R.V→R.V→Option (Fin R.A.card × Fin R.B.card)
  | .inl i,.inr j | .inr j,.inl i => some (i,j)
  | _,_ => none
theorem mixedPair_symm (a b:R.V) : R.mixedPair a b=R.mixedPair b a := by cases a <;>cases b <;>rfl
theorem mixedPair_some {a b:R.V} {i:Fin R.A.card} {j:Fin R.B.card} (h:R.mixedPair a b=some (i,j)) :
    s(a,b)=s(Sum.inl i,Sum.inr j) := by
  cases a with
  | inl u =>
    cases b with
    | inl _ => contradiction
    | inr v =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
  | inr v =>
    cases b with
    | inr _ => contradiction
    | inl u =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Sym2.eq_swap

def diffKey (a b:ℕ) := max a b-min a b
theorem diffKey_symm (a b:ℕ) : diffKey a b=diffKey b a := by unfold diffKey;rw [max_comm,min_comm]
theorem diffKey_of_le {a b:ℕ} (h:a≤b) : diffKey a b=b-a := by rw [diffKey,max_eq_right h,min_eq_left h]
noncomputable def code (a b:R.V) : ℤ ⊕ ℤ :=
  match R.mixedPair a b with
  | none => .inl (diffKey (R.label a) (R.label b):ℕ)
  | some (i,j) => .inr (R.Z j+(m:ℤ)*i)
noncomputable def ekey : Sym2 R.V→ℤ ⊕ ℤ := Sym2.lift ⟨R.code,fun a b => by unfold code;rw [mixedPair_symm,diffKey_symm]⟩
@[simp] theorem ekey_mk (i j:R.V): R.ekey s(i,j)=R.code i j := rfl
theorem lab_mem (z:R.V): R.label z∈R.A∪R.B := by
  cases z with
  | inl i => exact mem_union_left _ (rankAt_mem R.A i.isLt)
  | inr i => exact mem_union_right _ (rankAt_mem R.B i.isLt)

theorem lab_injective : Function.Injective R.label := by
  have same (S:Finset ℕ) (i j:Fin S.card) (h:rankAt S i=rankAt S j) : i=j := by
    simp only [rankAt,dif_pos i.isLt,dif_pos j.isLt] at h
    exact (S.orderEmbOfFin rfl).injective h
  have cross (i:Fin R.A.card) (j:Fin R.B.card) : rankAt R.A i≠rankAt R.B j := by
    intro eq
    have a := (R.left _ (rankAt_mem R.A i.isLt)).2
    have b := (R.right _ (rankAt_mem R.B j.isLt)).2
    rw [eq] at a
    linarith
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (same R.A i j h)
    | inr j => exact (cross i j h).elim
  | inr i =>
    cases j with
    | inr j => exact congrArg Sum.inr (same R.B i j h)
    | inl j => exact (cross j i h.symm).elim

/-- No local edge from one half can alias a local edge from the other. -/
theorem pure_label_key {i j u v:R.V} (hij:i≠j) (huv:u≠v)
    (he:diffKey (R.label i) (R.label j)=diffKey (R.label u) (R.label v)) : s(i,j)=s(u,v) := by
  have asc {a b c d:R.V} (h₁:R.label a<R.label b) (h₂:R.label c<R.label d)
      (g:diffKey (R.label a) (R.label b)=diffKey (R.label c) (R.label d)) : s(a,b)=s(c,d) := by
    rw [diffKey_of_le h₁.le,diffKey_of_le h₂.le] at g
    obtain ⟨x,y⟩:=R.unique _ (R.lab_mem a) _ (R.lab_mem b) _ (R.lab_mem c) _ (R.lab_mem d) h₁ h₂ g
    exact Sym2.eq_iff.mpr (Or.inl ⟨R.lab_injective x,R.lab_injective y⟩)
  rcases lt_or_gt_of_ne (R.lab_injective.ne hij) with h|h <;>
    rcases lt_or_gt_of_ne (R.lab_injective.ne huv) with h'|h'
  · exact asc h h' he
  · rw [Sym2.eq_swap (a:=u)]
    exact asc h h' (he.trans (diffKey_symm ..))
  · rw [Sym2.eq_swap (a:=i)]
    exact asc h h' ((diffKey_symm ..).trans he)
  · exact (Sym2.eq_swap.trans (asc h h' ((diffKey_symm ..).trans (he.trans (diffKey_symm ..))))).trans Sym2.eq_swap

theorem globally_unique_key {i j u v:R.V} (hij:i≠j) (huv:u≠v)
    (he:R.ekey s(i,j)=R.ekey s(u,v)) : s(i,j)=s(u,v) := by
  change R.code i j=R.code u v at he
  unfold code at he
  cases a:R.mixedPair i j with
  | none =>
    rw [a] at he
    cases b:R.mixedPair u v with
    | none =>
      rw [b] at he
      exact R.pure_label_key hij huv (Nat.cast_inj (R:=ℤ) |>.mp (Sum.inl.inj he))
    | some P => rw [b] at he;cases P;contradiction
  | some P =>
    obtain ⟨ii,jj⟩:=P
    rw [a] at he
    cases b:R.mixedPair u v with
    | none =>rw [b] at he;contradiction
    | some Q =>
      obtain ⟨uu,vv⟩:=Q
      rw [b] at he
      obtain ⟨jv,iu⟩ := R.key jj vv ii uu jj.isLt vv.isLt ii.isLt uu.isLt (Sum.inr.inj he)
      obtain rfl := Fin.ext jv
      obtain rfl := Fin.ext iu
      exact (R.mixedPair_some a).trans (R.mixedPair_some b).symm

end TrueRegister
end Erdos670.R5Clipped
