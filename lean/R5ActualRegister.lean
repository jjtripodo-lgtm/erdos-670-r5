import R5PhysicalRows
namespace Erdos670.R5Clipped
open Finset
structure TrueRegister (M m T:ℕ) (k α:ℝ) where
  A : Finset ℕ
  B : Finset ℕ
  Z : ℕ→ℤ
  mass : 9894/10000*k≤(A.card:ℝ)+(B.card:ℝ)
  width : (A.card:ℝ)≤5005/10000*k
  left : ∀ z∈A, z<M ∧ (z:ℝ)/(M:ℝ)<1/2
  right : ∀ z∈B, z<M ∧ 1/2≤(z:ℝ)/(M:ℝ)
  space : ∀ a∈A∪B,∀ b∈A∪B,a<b→T<b-a
  unique : ∀ a∈A∪B,∀ b∈A∪B,∀ c∈A∪B,∀ d∈A∪B,a<b→c<d→b-a=d-c→a=c ∧ b=d
  weakRank : ∀ i j : Fin A.card, i<j →
    let d:ℝ:=(rankAt A j-rankAt A i:ℕ)
    let r:ℝ:=(j.val-i.val:ℕ)
    r*(T:ℝ)≤d ∧ (m:ℝ)^2*|r^2/d-(k/(M:ℝ))^2*d|≤45/α^3
  round : ∀ j:ℕ, |(Z j:ℝ)/k^2-trueWarp ((m:ℝ)/k) ((rankAt B j:ℝ)/(M:ℝ))|≤m/(2*k^2)
  key : ∀ i j s t:ℕ, i<B.card → j<B.card → s<A.card → t<A.card →
    Z i+(m:ℤ)*s=Z j+(m:ℤ)*t → i=j ∧ s=t

/-- A single, actual finite rank and signed-row register paying all geometric
input gates, using one prime-power difference ruler and one selected translate. -/
theorem genuine_register {q:ℕ} (hq:IsPrimePow q) (big:(10^18)^100≤q+1) :
    let M:ℕ:=q^2+q+1
    let k:ℝ:=(q:ℝ)+1
    let α:=k^((100:ℝ)⁻¹)
    let m:=⌊α⌋₊
    let T:=⌊α^80⌋₊
    ScaleBudget α k M m T ∧ Nonempty (TrueRegister M m T k α) := by
  let M:ℕ:=q^2+q+1
  letI:NeZero M:=⟨by dsimp [M];omega⟩
  let k:ℝ:=(q:ℝ)+1
  let α:=k^((100:ℝ)⁻¹)
  let m:=⌊α⌋₊
  let T:=⌊α^80⌋₊
  have hk:0<k:=by dsimp [k];positivity
  have hM:0<(M:ℝ):=by exact_mod_cast NeZero.pos M
  have hak:α^100=k:=Real.rpow_inv_natCast_pow hk.le (by decide)
  have ha:(10:ℝ)^18≤α:=le_of_pow_le_pow_left₀ (n:=100) (by decide) (Real.rpow_nonneg hk.le _)
    (by rw [hak];dsimp [k];exact_mod_cast big)
  have sc : ScaleBudget α k M m T := actual_scale_budget ha hak
    (by dsimp [M,k];push_cast;nlinarith only [sq_nonneg (q:ℝ)])
    (by dsimp [M,k];push_cast;nlinarith only [Nat.cast_nonneg q (α:=ℝ)])
  obtain ⟨W,hcard,hu,hmass,hlabs,_,hweak,hcap,az,aL,am,levels,hsp,uniq,hwr⟩:=concrete_label_witness hq big
  let cut:=⌈(M:ℝ)/2⌉₊
  let A:=W.labels.filter (fun z=>z<cut)
  let B:=W.labels.filter (fun z=>¬z<cut)
  have hleft : A=weakRows W.ruler W.shift cut T := weak_rows_are_actual W hlabs hweak
  have hwidth : (A.card:ℝ)≤5005/10000*k := by rw [hleft];exact genuine_weak_population ha hak W.ruler W.shift T hcard hu
  have un : A∪B=W.labels := filter_union_filter_not_eq ..
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hzA hzB
    exact (mem_filter.mp hzB).2 (mem_filter.mp hzA).2
  have ncard : A.card+B.card=W.labels.card := (card_union_of_disjoint dis).symm.trans (congrArg card un)
  have kept (z:ℕ) (hz:z∈W.labels) : z<M ∧ (z:ZMod M)∈W.kept := by
    rw [hlabs] at hz
    obtain ⟨u,huu,e⟩ := mem_image.mp (mem_sdiff.mp hz).1
    subst z
    exact ⟨ZMod.val_lt u,by rw [ZMod.natCast_zmod_val];exact huu⟩
  have left (z:ℕ) (hz:z∈A) : z<M ∧ (z:ℝ)/(M:ℝ)<1/2 := by
    obtain ⟨hU,hc⟩:=mem_filter.mp hz
    exact ⟨(kept z hU).1,(div_lt_iff₀ hM).mpr (by linarith [Nat.lt_ceil.mp hc])⟩
  have right (z:ℕ) (hz:z∈B) : z<M ∧ (z:ZMod M)∈W.kept ∧ (1/2:ℝ)≤(z:ℝ)/(M:ℝ) := by
    obtain ⟨hU,hc⟩:=mem_filter.mp hz
    have h:=Nat.ceil_le.mp (le_of_not_gt hc)
    exact ⟨(kept z hU).1,(kept z hU).2,(le_div_iff₀ hM).mpr (by linarith)⟩
  have hm:0<m:=by exact_mod_cast sc.pos.2.2.1
  let τ:=fun j => (rankAt B j:ℝ)/(M:ℝ)
  obtain ⟨bin,hbin,cap,mark⟩ := sorted_chart_bins B W.kept W.grid hk az aL am hm levels right hcap
  have tb (j:ℕ) (hj:j<B.card) : τ j∈Set.Icc (1/2:ℝ) 1 := by
    have h:=right _ (rankAt_mem B hj)
    exact ⟨h.2.2,(div_le_one hM).mpr (by exact_mod_cast h.1.le)⟩
  have tm (i j:ℕ) (h:i≤j) (hj:j<B.card) : τ i≤τ j := by
    rcases h.eq_or_lt with rfl|l
    · rfl
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (rankAt_lt B l hj).le) hM.le
  obtain ⟨round,key⟩:=true_row_schedule hk hm (sc.eta_tiny.trans (by norm_num)) hwidth τ tb tm bin hbin cap mark
  refine ⟨sc,⟨⟨A,B,_,?_,hwidth,left,fun z hz=>⟨(right z hz).1,(right z hz).2.2⟩,?_,?_,?_,round,key⟩⟩⟩
  · rw [←Nat.cast_add,ncard]
    exact hmass
  · rw [un]; exact hsp
  · rw [un]; exact uniq
  · intro i j hij
    have il:=rankAt_mem A i.isLt
    have jl:=rankAt_mem A j.isLt
    have iz:=rankAt_lt A hij j.isLt
    have ranks : (A.filter (fun z=>rankAt A i≤z ∧ z<rankAt A j)).card=j.val-i.val := by
      simpa only [rankAt,dif_pos i.isLt,dif_pos j.isLt] using sorted_interval_card A hij.le
    have spr := interval_rank_mul_le A T (rankAt A i) (rankAt A j) jl (fun a ha b hb hab =>
      (hsp a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).le)
    rw [ranks] at spr
    have H:=hwr (rankAt A i) (hleft ▸ il) (rankAt A j) (hleft ▸ jl) iz
    change _ ≤_ at H
    rw [←hleft,ranks] at H
    exact ⟨by simpa only [Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr spr,H⟩

end Erdos670.R5Clipped
