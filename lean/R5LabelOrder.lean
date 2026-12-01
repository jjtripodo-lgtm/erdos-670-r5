import R5FullLabelSource
import Mathlib.Data.Finset.Sort

namespace Erdos670.R5Clipped
open Finset

/-- Sorting is a bijection, including at zero/one cardinality.  The number
of retained labels in a genuine half-open interval equals the rank DIFFERENCE. -/
theorem sorted_interval_card (S:Finset ℕ) {i j:Fin S.card} (_hij:i≤j) :
   (S.filter (fun z => S.orderEmbOfFin rfl i≤z ∧ z<S.orderEmbOfFin rfl j)).card=j.val-i.val := by
  let e := S.orderEmbOfFin rfl
  let f (a:ℕ) := if h:a<S.card then e ⟨a,h⟩ else 0
  have heq : (Finset.Ico i.val j.val).image f=S.filter (fun z => e i≤z ∧ z<e j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
      obtain ⟨hia,haj⟩:=mem_Ico.mp ha
      have hal:=haj.trans j.isLt
      simp only [f,dif_pos hal,mem_filter]
      exact ⟨S.orderEmbOfFin_mem _ _,e.monotone (by exact hia),e.strictMono (by exact haj)⟩
    · intro hx
      obtain ⟨hxS,hl,hh⟩:=mem_filter.mp hx
      have hxR : x∈Set.range e := by rw [show Set.range e=(S:Set ℕ) from range_orderEmbOfFin S rfl];exact hxS
      obtain ⟨a,rfl⟩:=hxR
      exact mem_image.mpr ⟨a.val,mem_Ico.mpr ⟨e.le_iff_le.mp hl,e.lt_iff_lt.mp hh⟩,by simp [f]⟩
  rw [←heq,card_image_of_injOn,Nat.card_Ico]
  intro x hx y hy h
  have xx:= (mem_Ico.mp hx).2.trans j.isLt
  have yy:= (mem_Ico.mp hy).2.trans j.isLt
  simp only [f,dif_pos xx,dif_pos yy] at h
  exact congrArg Fin.val (e.injective h)

/-- The literal lower half of the selected ordinary labels is `weakRows`.
Consequently its ranks are those in the globally deleted Singer source. -/
theorem weak_rows_are_actual {M T:ℕ} [NeZero M] (W:LabelWitness M)
    (hU : W.labels=W.kept.image ZMod.val \ shortLower (ordinary W.ruler W.shift) T)
    (hW : ∀ z∈gridBand M 0 (1/2), z∈W.kept ↔ z-W.shift∈W.ruler) :
    W.labels.filter (fun n=>n<⌈(M:ℝ)/2⌉₊)=weakRows W.ruler W.shift ⌈(M:ℝ)/2⌉₊ T := by
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have hh {n:ℕ} (hn:n<⌈(M:ℝ)/2⌉₊) : n<M ∧ (n:ℝ)/(M:ℝ)<1/2 := by
    have h := Nat.lt_ceil.mp hn
    refine ⟨by exact_mod_cast (show (n:ℝ)<(M:ℝ) by linarith), (div_lt_iff₀ hM).mpr (by linarith)⟩
  have wrap {n:ℕ} (hn:n<⌈(M:ℝ)/2⌉₊) : (n:ZMod M)∈gridBand M 0 (1/2) := by
    simp only [gridBand,mem_filter,mem_univ,true_and,ZMod.val_natCast_of_lt (hh hn).1]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hM.le,(hh hn).2⟩
  ext n
  rw [hU]
  simp only [weakRows,mem_filter,mem_sdiff,mem_image,ordinary,mem_range]
  constructor
  · rintro ⟨⟨⟨z,hz,rfl⟩,hd⟩,hn⟩
    rw [ZMod.natCast_zmod_val]
    have hwa :=wrap hn
    rw [ZMod.natCast_zmod_val] at hwa
    exact ⟨⟨⟨ZMod.val_lt z,(hW z hwa).mp hz⟩,hd⟩,hn⟩
  · rintro ⟨⟨⟨_,hnA⟩,hd⟩,hn⟩
    exact ⟨⟨⟨(n:ZMod M),(hW _ (wrap hn)).mpr hnA,ZMod.val_natCast_of_lt (hh hn).1⟩,hd⟩,hn⟩

/-- The sharp needed width is on the ACTUAL number of weak labels, not a
hypothetical half of the retained total. The ceiling grid endpoint costs at most one. -/
theorem genuine_weak_population {q:ℕ} {α:ℝ} (hα:(10:ℝ)^18≤α) (hk:α^100=(q:ℝ)+1)
    (A:Finset (ZMod (q^2+q+1))) (t:ZMod (q^2+q+1)) (T:ℕ) (hA:A.card=q+1)
    (hu:∀ u∈A,∀ v∈A,∀ c∈A,∀ d∈A,u≠v → u-v=c-d → u=c) :
    ((weakRows A t ⌈((q^2+q+1:ℕ):ℝ)/2⌉₊ T).card:ℝ)≤5005/10000*((q:ℝ)+1) := by
  let M:=q^2+q+1
  letI:NeZero M:=⟨by dsimp [M];omega⟩
  let k:ℝ:=(q:ℝ)+1
  let cut:=⌈(M:ℝ)/2⌉₊
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have hK : 0<k := by dsimp [k];positivity
  have h1 : 1≤α := by linarith
  have h2 : 2≤α := by linarith
  have ha50 : 2≤α^50 := by linarith [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) h2 50]
  have hl : α^200≤2*(M:ℝ) := by
    rw [show α^200=(α^100)^2 by ring,hk];unfold M;push_cast;nlinarith only [sq_nonneg (q:ℝ)]
  have hhi : (M:ℝ)≤α^200 := by
    rw [show α^200=(α^100)^2 by ring,hk];unfold M;push_cast;nlinarith only [Nat.cast_nonneg q (α:=ℝ)]
  have ha0 : 0≤α := by linarith
  have h150 : α^150≤(M:ℝ) := by
    have h := mul_le_mul_of_nonneg_left ha50 (pow_nonneg ha0 150)
    nlinarith only [h,hl,show α^150*α^50=α^200 by ring]
  have hcut : cut≤M := Nat.ceil_le.mpr (by linarith)
  have hnc : M≤A.card^2 := by rw [hA];dsimp [M];nlinarith only
  have hcard : (A.card:ℝ)=k := by rw [hA,Nat.cast_add,Nat.cast_one]
  have D:=scaled_discrepancy (M:=M) A hu hnc ((0:ZMod M)-t) hcut h2 (hcard.trans hk.symm).le h150 hhi
  have oc:=ordinary_interval_card A t (x:=0) (y:=cut) (by omega) hcut
  simp only [Nat.sub_zero] at oc
  have sub : weakRows A t cut T ⊆ (ordinary A t).filter (fun z => 0≤z ∧ z<cut) := by
    intro z hz
    obtain ⟨hs,hlo⟩:=mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1,Nat.zero_le _,hlo⟩
  have hweak := Finset.card_le_card sub
  rw [oc] at hweak
  have hweak' : ((weakRows A t cut T).card:ℝ)≤((hits A ((0:ZMod M)-t) cut).card:ℝ) := by exact_mod_cast hweak
  have hc : (cut:ℝ)<(M:ℝ)/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hm : k≤(M:ℝ) := by dsimp [k,M];push_cast;nlinarith only [sq_nonneg (q:ℝ)]
  have hrat: k/(M:ℝ)≤1 := (div_le_one hM).mpr hm
  have mul := mul_le_mul_of_nonneg_right hc.le (div_nonneg hK.le hM.le)
  have eq : ((M:ℝ)/2+1)*(k/(M:ℝ))=k/2+k/(M:ℝ) := by field_simp
  rw [eq] at mul
  rw [hcard] at D
  have hh : 100000*α^75≤k := by
    have p := pow_le_pow_right₀ h1 (by decide : 76≤100)
    have pp := mul_le_mul_of_nonneg_left (show 100000≤α by linarith) (pow_nonneg ha0 75)
    nlinarith only [p,pp,hk,show α^75*α=α^76 by ring]
  have big : 10000≤k := by rw [show k=α^100 from hk.symm];linarith [pow_le_pow_right₀ h1 (by decide : 1≤100)]
  change ((weakRows A t cut T).card:ℝ)≤5005/10000*k
  linarith [(abs_le.mp D).2]

end Erdos670.R5Clipped
