import R5Retention
import Mathlib.Algebra.Order.Floor.Semifield

/-! One genuine prime-power source meets the integrated 98.94% retention bound,
all strong chart caps, globally unique ordinary differences and the true weak
rank control. No asymptotic randomness or Fourier input is assumed. -/
namespace Erdos670.R5Clipped
open Finset
open DiameterConstruction

structure LabelWitness (M : ℕ) [NeZero M] where
  ruler : Finset (ZMod M)
  shift : ZMod M
  kept : Finset (ZMod M)
  labels : Finset ℕ
  cells : ℕ
  grid : ℕ → ℝ

/-- The finite label engine for the R⁵ theorem. It is not a Euclidean placement.
At this deliberately coarse onset m is so large that all loss constants fit
inside the certified chart-area margin. -/
theorem concrete_label_witness {q : ℕ} (hq : IsPrimePow q) (hqbig : (10^18)^100≤q+1) :
    let M : ℕ := q^2+q+1
    letI : NeZero M := ⟨by omega⟩
    let k : ℝ := (q:ℝ)+1
    let α := k^((100:ℝ)⁻¹)
    let m := ⌊α⌋₊
    let T := ⌊α^80⌋₊
    ∃ W : LabelWitness M, W.ruler.card=q+1 ∧
      (∀ u∈W.ruler,∀ v∈W.ruler,∀ c∈W.ruler,∀ d∈W.ruler,u≠v → u-v=c-d → u=c) ∧
      9894/10000*k≤(W.labels.card:ℝ) ∧
      W.labels=W.kept.image ZMod.val \ shortLower (ordinary W.ruler W.shift) T ∧
      (∀ z∈W.kept, z-W.shift∈W.ruler) ∧
      (∀ z∈gridBand M 0 (1/2), z∈W.kept ↔ z-W.shift∈W.ruler) ∧
      (∀ i<W.cells, (W.kept∩gridBand M (W.grid i) (W.grid (i+1))).card≤m/10000) ∧
      W.grid 0=1/2 ∧ W.grid W.cells=1 ∧ Monotone W.grid ∧
      (∀ i, chartPrim (W.grid i)=min ((i:ℝ)*(m:ℝ)/(10000*k)) (chartPrim 1)) ∧
      (∀ x∈W.labels,∀ y∈W.labels,x<y → T<y-x) ∧
      (∀ a∈W.labels,∀ b∈W.labels,∀ c∈W.labels,∀ d∈W.labels,
        a<b → c<d → b-a=d-c → a=c ∧ b=d) ∧
      (∀ x∈weakRows W.ruler W.shift ⌈(M:ℝ)/2⌉₊ T,
        ∀ y∈weakRows W.ruler W.shift ⌈(M:ℝ)/2⌉₊ T,x<y →
          let d : ℝ := (y-x:ℕ)
          let r : ℝ := ((weakRows W.ruler W.shift ⌈(M:ℝ)/2⌉₊ T).filter (fun u=> x≤u ∧ u<y)).card
          (m:ℝ)^2*|r^2/d-(k/(M:ℝ))^2*d|≤45/α^3) := by
  dsimp only
  let M := q^2+q+1
  letI : NeZero M := ⟨by dsimp [M];omega⟩
  let k := (q:ℝ)+1
  let α := k^((100:ℝ)⁻¹)
  let m := ⌊α⌋₊
  let T := ⌊α^80⌋₊
  let Δ := (m:ℝ)/(10000*k)
  have hk : 0<k := by dsimp [k]; positivity
  have ha0 : 0≤α := Real.rpow_nonneg hk.le _
  have hak : α^100=k := Real.rpow_inv_natCast_pow hk.le (by decide)
  have ha : (10:ℝ)^18≤α := le_of_pow_le_pow_left₀ (n:=100) (by decide) ha0
    (by rw [hak]; dsimp [k];exact_mod_cast hqbig)
  have hm : 1≤(m:ℝ) := by
    apply Nat.one_le_cast.mpr (Nat.floor_pos.mpr (by linarith))
  have hΔ : 0<Δ := div_pos (by linarith) (by positivity)
  have hM : k≤(M:ℝ) := by dsimp [k,M];push_cast;nlinarith only [sq_nonneg (q:ℝ)]
  obtain ⟨L,a,hL,hLb,az,aL,am,ar,atheta,astep⟩ := chart_partition hΔ
  let weak := gridBand M 0 (1/2)
  let bin := fun i:Fin L => gridBand M (a i) (a (i+1:ℕ))
  let cap := fun _:Fin L => m/10000
  obtain ⟨D⟩ := singer_exists hq
  let A := D.carrier
  have hA : A.card=q+1 := D.card_eq
  have hrA : (A.card:ℝ)=k := by rw [hA,Nat.cast_add,Nat.cast_one]
  have hu : ∀ u∈A, ∀ v∈A, ∀ c∈A, ∀ d∈A, u≠v → u-v=c-d → u=c :=
    fun _ h₁ _ h₂ _ h₃ _ h₄ => SingerDiffSet_diff_inj D h₁ h₂ h₃ h₄
  have hsize : Fintype.card (ZMod M)≤A.card^2 := by rw [ZMod.card,hA];dsimp [M];nlinarith only
  obtain ⟨t,ht⟩ := exists_clipped_difference_translate A weak univ bin cap hu hsize
  let weak' := weak.filter (fun z => z-t∈A)
  let b' := fun i:Fin L => (bin i).filter (fun z => z-t∈A)
  have hpair {i j : Fin L} (h : i<j) : Disjoint (bin i) (bin j) :=
    gridBand_disjoint (am (Nat.succ_le_iff.mpr h))
  have wd (i:Fin L) : Disjoint weak (bin i) := gridBand_disjoint (ar i).1
  obtain ⟨S,F,hS,hweak,hF,hinter,hcard⟩ := realize_capped_profile univ weak' b' cap
    (fun i _ j _ hij => (if h:i<j then hpair h else (hpair (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm).mono
      (filter_subset ..) (filter_subset ..))
    (fun i _ => (wd i).mono (filter_subset ..) (filter_subset ..))
  let bad := shortLower (ordinary A t) T
  let U := S.image ZMod.val \ bad
  let W : LabelWitness M := ⟨A,t,S,U,L,a⟩
  have hbad : bad.card≤T := shortLower_card _ _ (fun _ h₁ _ h₂ _ h₃ _ h₄ h₅ h₆ h₇ =>
    (ordinary_diff_inj A t hu h₁ h₂ h₃ h₄ h₅ h₆ h₇).1)
  have hs (x) (hx : x∈S) : x-t∈A := by
    rw [hS] at hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).2
    · obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h
      exact (mem_filter.mp ((hF i hi).1 hb)).2
  have hreal {u : ℕ} (h : u∈S.image ZMod.val) : u∈ordinary A t := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z),by rw [ZMod.natCast_zmod_val];exact hs z hz⟩
  have hU {z : ℕ} (hz : z∈U) := hreal (mem_sdiff.mp hz).1
  refine ⟨W,hA,hu,?_,rfl,hs,fun z hz => ⟨hs z,fun h => hweak (mem_filter.mpr ⟨hz,h⟩)⟩,
    ?_,az,aL,am,?_,?_,?_,?_⟩
  · have hpay := complete_grid_payment (M:=M) a az aL am ar hk hm (J:=10000)
      (by norm_num) hM (fun i hi => (astep i hi).2)
    have hcap : (⌊(m:ℝ)/(10000:ℝ)⌋₊:ℝ)=(m/10000:ℕ) := by
      exact_mod_cast (Nat.floor_div_eq_div (K:=ℝ) m 10000)
    rw [hcap] at hpay
    simp only [ZMod.card,hrA] at ht
    change _≤(weak'.card:ℝ)+(∑ i, min (b' i).card (cap i):ℕ) at ht
    rw [←Nat.cast_add,show weak'.card+∑ i, min (b' i).card (cap i)=S.card from hcard.symm] at ht
    have hidx : (S.image ZMod.val).card=S.card := card_image_of_injOn (fun _ _ _ _ h => ZMod.val_injective _ h)
    have hloss := card_le_card_sdiff_add_card (s:=S.image ZMod.val) (t:=bad)
    rw [hidx] at hloss
    have hcnt : S.card≤U.card+T := hloss.trans (Nat.add_le_add_left hbad _)
    have hcnt' : (S.card:ℝ)≤(U.card:ℝ)+(T:ℝ) := by exact_mod_cast hcnt
    have hp := (hpay.trans ht).trans hcnt'
    have H : (L:ℝ)≤10000*k/(m:ℝ)+1 := by
      apply hLb.trans
      dsimp [Δ]
      rw [one_div_div]
    apply retention_margin (a:=α) (m:=(m:ℝ)) (T:=(T:ℝ)) (L:=(L:ℝ)) ha hak.symm _ (Nat.floor_le ha0)
      (Nat.floor_le (pow_nonneg ha0 _)) H hp
    have hh := Nat.lt_floor_add_one α
    change α<(m:ℝ)+1 at hh
    linarith
  · intro i hi
    let j : Fin L := ⟨i,hi⟩
    have eq' : S∩bin j=S∩b' j := by
      ext z
      simp only [b',mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2,hs z h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩
    change (S∩bin j).card≤cap j
    rw [eq',hinter j (mem_univ j),(hF j (mem_univ j)).2]
    exact min_le_right _ _
  · intro i
    simpa only [Δ,mul_div_assoc] using atheta i
  · intro x hx y hy h
    exact surviving_spacing (mem_sdiff.mpr ⟨hU hx,(mem_sdiff.mp hx).2⟩) (hU hy) h
  · intro x hx y hy c hc d hd h₁ h₂ h₃
    exact ordinary_diff_inj A t hu (hU hx) (hU hy) (hU hc) (hU hd) h₁ h₂ h₃
  · intro x hx y hy hxy
    have ha2 : 2≤α := by linarith
    have hstart : α^200=k^2 := by rw [←hak];ring
    have hlo : α^200≤2*(M:ℝ) := by rw [hstart];dsimp [M,k];push_cast;nlinarith only [sq_nonneg (q:ℝ)]
    have hhi : (M:ℝ)≤α^200 := by rw [hstart];dsimp [M,k];push_cast;nlinarith only [Nat.cast_nonneg q (α:=ℝ)]
    have h := actual_weak_rank A t ⌈(M:ℝ)/2⌉₊ hu ha2 (hak.trans hrA.symm) hlo hhi hx hy hxy
    simpa only [hrA] using h

end Erdos670.R5Clipped
