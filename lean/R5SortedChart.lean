import R5LabelOrder
import R5WarpInverse
namespace Erdos670.R5Clipped
open Finset
noncomputable def rankAt (S:Finset ℕ) (j:ℕ) := if h:j<S.card then S.orderEmbOfFin rfl ⟨j,h⟩ else 0
theorem rankAt_mem (S:Finset ℕ) {j:ℕ} (h:j<S.card) : rankAt S j∈S := by
  rw [rankAt,dif_pos h];exact orderEmbOfFin_mem _ _ _
theorem rankAt_lt (S:Finset ℕ) {i j:ℕ} (h:i<j) (hj:j<S.card) : rankAt S i<rankAt S j := by
  simp only [rankAt,dif_pos (h.trans hj),dif_pos hj]
  exact (S.orderEmbOfFin rfl).strictMono h

theorem find_chart_cell (a:ℕ→ℝ) (L:ℕ) {s:ℝ} (h0:a 0≤s) (hL:s<a L) :
    ∃ i:ℕ, i<L ∧ a i≤s ∧ s<a (i+1) := by
  by_contra! H
  have step (i) (hi:i≤L) : a i≤s := by
    induction i with
    | zero => exact h0
    | succ i h => exact le_of_not_gt (fun hh=> (not_lt.mpr (H i (by omega) (h (by omega)))) hh)
  linarith [step L le_rfl]

/-- Binning the *ordered actual retained rows* pays exactly the occupancy
condition on integer ranks. There is no distinction at a partial terminal bin. -/
theorem sorted_chart_bins {M m L:ℕ} [NeZero M] (S:Finset ℕ) (kept:Finset (ZMod M))
    (a:ℕ→ℝ) {k:ℝ} (_hk:0<k) (h0:a 0=1/2) (hL:a L=1) (am:Monotone a)
    (_hm:0<m) (lvl:∀ i, chartPrim (a i)=min ((i:ℝ)*(m:ℝ)/(10000*k)) (chartPrim 1))
    (rows:∀ z∈S, z<M ∧ (z:ZMod M)∈kept ∧ (1/2:ℝ)≤(z:ℝ)/(M:ℝ))
    (cap:∀ i<L,(kept∩gridBand M (a i) (a (i+1))).card≤m/10000) :
    let τ := fun j => (rankAt S j:ℝ)/(M:ℝ)
    ∃ B:ℕ→ℕ, (∀ i j, i≤j → j<S.card → B i≤B j) ∧
      (∀ z, ((range S.card).filter (fun j=>B j=z)).card≤m/10000) ∧
      (∀ j, j<S.card →
       ((m:ℝ)/(10000*k))*(B j:ℝ)≤chartPrim (τ j) ∧ chartPrim (τ j)<((m:ℝ)/(10000*k))*((B j:ℝ)+1)) := by
  let τ := fun j => (rankAt S j:ℝ)/(M:ℝ)
  have hp : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have bound (j:ℕ) (hj:j<S.card) : (1/2:ℝ)≤τ j ∧ τ j<1 := by
    obtain ⟨hM,_,hw⟩:=rows _ (rankAt_mem S hj)
    exact ⟨hw,(div_lt_one hp).mpr (by exact_mod_cast hM)⟩
  have choices (j) : ∃ i, j<S.card → i<L ∧ a i≤τ j ∧ τ j<a (i+1) := by
    by_cases h:j<S.card
    · have G:=find_chart_cell a L (s:=τ j) (h0 ▸ (bound j h).1) (hL ▸ (bound j h).2)
      exact ⟨G.choose,fun _=>G.choose_spec⟩
    · exact ⟨0,fun hj=>(h hj).elim⟩
  choose B hB using choices
  have half (i:ℕ) (hi:i≤L) : (1/2:ℝ)≤a i ∧ a i≤1 := ⟨h0 ▸ am (Nat.zero_le i),hL ▸ am hi⟩
  have cmp {j i:ℕ} (hij:i≤j) (hj:j<S.card) : τ i≤τ j := by
    rcases hij.eq_or_lt with rfl|h
    · rfl
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (rankAt_lt S h hj).le) hp.le
  refine ⟨B,?_,?_,?_⟩
  · intro i j hij hj
    by_contra! hn
    have li:=(hB i (hij.trans_lt hj)).2.1
    have rj:=(hB j hj).2.2
    linarith [am (show B j+1≤B i from hn),cmp hij hj]
  · intro z
    by_cases hz:z<L
    · apply le_trans (card_le_card_of_injOn (t:=kept∩gridBand M (a z) (a (z+1))) (fun j:ℕ=>(rankAt S j:ZMod M)) ?_ ?_) (cap z hz)
      · intro j hj
        obtain ⟨hj,e⟩:=mem_filter.mp hj
        have jj:=mem_range.mp hj
        obtain ⟨hm',hke,_⟩:=rows _ (rankAt_mem S jj)
        obtain ⟨_,l,r⟩:=hB j jj
        rw [e] at l r
        exact mem_inter.mpr ⟨hke,mem_filter.mpr ⟨mem_univ _,by rw [ZMod.val_natCast_of_lt hm'];exact ⟨l,r⟩⟩⟩
      · intro i hi j hj he
        have ii := mem_range.mp (mem_filter.mp hi).1
        have jj := mem_range.mp (mem_filter.mp hj).1
        have e := congrArg ZMod.val he
        change (rankAt S i:ZMod M).val=(rankAt S j:ZMod M).val at e
        rw [ZMod.val_natCast_of_lt (rows _ (rankAt_mem S ii)).1,ZMod.val_natCast_of_lt (rows _ (rankAt_mem S jj)).1] at e
        rcases lt_trichotomy i j with h|h|h
        · exact False.elim ((rankAt_lt S h jj).ne e)
        · exact h
        · exact False.elim ((rankAt_lt S h ii).ne e.symm)
    · have e : (range S.card).filter (fun j=>B j=z)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hj,ej⟩ := mem_filter.mp hj
        exact hz (ej ▸ (hB j (mem_range.mp hj)).1)
      rw [e,card_empty];omega
  · intro j hj
    obtain ⟨hi,l,r⟩ := hB j hj
    obtain ⟨t0,t1⟩:=bound j hj
    have ha:=half (B j) hi.le
    have ha':=half (B j+1) hi
    have ca := (chartPrim_advance ha.1 l t1.le).1
    have cb := (chartPrim_advance t0 r.le ha'.2).1
    have ct := (chartPrim_advance t0 t1.le le_rfl).1
    have eq0 := lvl (B j)
    have eq1 := lvl (B j+1)
    have clt : chartPrim (a (B j))<chartPrim 1 := by linarith
    rw [min_eq_left (le_of_lt ((min_lt_iff.mp (eq0 ▸ clt)).resolve_right (lt_irrefl _)))] at eq0
    have e1 := eq1.trans_le (min_le_left ..)
    push_cast at e1
    dsimp only
    constructor <;> linarith [show (m:ℝ)/(10000*k)*(B j:ℝ)=(B j:ℝ)*(m:ℝ)/(10000*k) by ring,
      show (m:ℝ)/(10000*k)*((B j:ℝ)+1)=((B j:ℝ)+1)*(m:ℝ)/(10000*k) by ring]

end Erdos670.R5Clipped
