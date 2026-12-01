import R5WeakRankError
import R5SingerSource
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual ordinary labels, deletion cost, and the rank gap of a weak pair. -/
namespace Erdos670.R5Clipped
open Finset
variable {M : ℕ} [NeZero M]

/-- Ordinary representatives, lifted ONCE for the whole chosen translate. -/
def ordinary (A : Finset (ZMod M)) (t : ZMod M) : Finset ℕ :=
  (range M).filter (fun i => (i:ZMod M)-t∈A)

omit [NeZero M] in
theorem ordinary_diff_inj (A : Finset (ZMod M)) (t : ZMod M)
    (huniq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a≠b → a-b=c-d → a=c)
    {a b c d : ℕ} (ha : a∈ordinary A t) (hb : b∈ordinary A t)
    (hc : c∈ordinary A t) (hd : d∈ordinary A t)
    (hab : a<b) (hcd : c<d) (he : b-a=d-c) : a=c ∧ b=d := by
  have hm {u : ℕ} (hu : u∈ordinary A t) : u<M ∧ (u:ZMod M)-t∈A := by
    simpa [ordinary] using hu
  obtain ⟨haM,haA⟩ := hm ha
  obtain ⟨hbM,hbA⟩ := hm hb
  obtain ⟨hcM,hcA⟩ := hm hc
  obtain ⟨hdM,hdA⟩ := hm hd
  have heq {x y : ℕ} (hx : x<M) (hy : y<M) (h : (x:ZMod M)-t=(y:ZMod M)-t) : x=y := by
    have hi := congrArg ZMod.val (sub_left_inj.mp h)
    simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using hi
  have hn := huniq _ hbA _ haA _ hdA _ hcA (fun h => (Nat.ne_of_gt hab) (heq hbM haM h)) (by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,←Nat.cast_sub hab.le,←Nat.cast_sub hcd.le,he])
  have hb' := heq hbM hdM hn
  omega

/-- All lower endpoints that would realize a short positive ordinary difference. -/
def shortLower (S : Finset ℕ) (T : ℕ) : Finset ℕ :=
  S.filter (fun a => ∃ b∈S, a<b ∧ b-a≤T)

theorem shortLower_card (S : Finset ℕ) (T : ℕ)
    (hun : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a<b → c<d → b-a=d-c → a=c) : (shortLower S T).card≤T := by
  classical
  let B := shortLower S T
  have hB {u : ℕ} (hu : u∈B) : u∈S ∧ ∃ v∈S, u<v ∧ v-u≤T := mem_filter.mp hu
  let f (a : ℕ) := if h : a∈B then (hB h).2.choose-a else 0
  have hf {u : ℕ} (hu : u∈B) : ∃ v∈S, u<v ∧ v-u=f u ∧ f u≤T := by
    dsimp only [f]
    rw [dif_pos hu]
    exact ⟨_,(hB hu).2.choose_spec.1,(hB hu).2.choose_spec.2.1,rfl,
      (hB hu).2.choose_spec.2.2⟩
  have hc := card_le_card_of_injOn (s:=B) (t:=Icc 1 T) f (by
    intro i hi
    obtain ⟨v,_,hv,hvu,hf⟩ := hf hi
    exact mem_Icc.mpr ⟨by omega,hf⟩) (by
    intro a ha c hc he
    obtain ⟨b,hb,hab,hba,_⟩ := hf ha
    obtain ⟨d,hd,hcd,hdc,_⟩ := hf hc
    exact hun a (hB ha).1 b hb c (hB hc).1 d hd hab hcd (by omega))
  simpa only [Nat.card_Icc,Nat.add_one_sub_one] using hc

theorem surviving_spacing {S : Finset ℕ} {T a b : ℕ}
    (ha : a∈S \ shortLower S T) (hb : b∈S) (hab : a<b) : T<b-a := by
  by_contra! hn
  exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,b,hb,hab,hn⟩)

/-- The true retained rank gap is the count in [x,y); if successive sites are
T-spaced, r*T≤y−x, including the last spacing against the actual right endpoint. -/
theorem interval_rank_mul_le (S : Finset ℕ) (T x y : ℕ) (hy : y∈S)
    (hspace : ∀ a∈S, ∀ b∈S, a<b → T≤b-a) :
    (S.filter (fun u => x≤u ∧ u<y)).card*T ≤ y-x := by
  let I := S.filter (fun u => x≤u ∧ u<y)
  have hI {a : ℕ} (ha : a∈I) : a∈S ∧ x≤a ∧ a<y := mem_filter.mp ha
  let f (p : ℕ×ℕ) := p.1+p.2
  have hc := card_le_card_of_injOn (s:=I ×ˢ range T) (t:=Ico x y) f (by
    rintro ⟨a,j⟩ h
    obtain ⟨ha,hj⟩ := mem_product.mp h
    have h0 := hI ha
    have := hspace a h0.1 y hy h0.2.2
    have := mem_range.mp hj
    apply mem_Ico.mpr
    dsimp [f]
    omega) (by
    rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj he
    obtain ⟨ha,hi⟩ := mem_product.mp hai
    obtain ⟨hb,hj⟩ := mem_product.mp hbj
    have hil := mem_range.mp hi
    have hjl := mem_range.mp hj
    change a+i=b+j at he
    have hab : a=b := by
      rcases lt_trichotomy a b with h|h|h
      · have := hspace _ (hI ha).1 _ (hI hb).1 h
        omega
      · exact h
      · have := hspace _ (hI hb).1 _ (hI ha).1 h
        omega
    exact Prod.ext hab (by omega))
  simpa only [card_product,card_range,Nat.card_Ico] using hc

omit [NeZero M] in
/-- Exact tie between interval occupancy of the *same* cyclic translate
and the true ordinary half-open interval, with no wraparound ambiguity. -/
theorem ordinary_interval_card (A : Finset (ZMod M)) (t : ZMod M)
    {x y : ℕ} (hxy : x≤y) (hy : y≤M) :
    ((ordinary A t).filter (fun u => x≤u ∧ u<y)).card=(hits A ((x:ZMod M)-t) (y-x)).card := by
  let B := hits A ((x:ZMod M)-t) (y-x)
  have heq : B.image (fun j => x+j) = (ordinary A t).filter (fun u => x≤u ∧ u<y) := by
    ext u
    simp only [B,mem_image,hits,mem_filter,mem_range,ordinary]
    constructor
    · rintro ⟨j,⟨hj,hm⟩,rfl⟩
      have hr : ((x+j:ℕ):ZMod M)-t=(x:ZMod M)-t+j := by push_cast; abel
      rw [hr]
      exact ⟨⟨by omega,hm⟩,by omega,by omega⟩
    · rintro ⟨⟨_,hm⟩,hu,hv⟩
      refine ⟨u-x,⟨by omega,?_⟩,by omega⟩
      rw [Nat.cast_sub hu]
      rw [show (x:ZMod M)-t+((u:ZMod M)-x)=(u:ZMod M)-t by abel]
      exact hm
  rw [←heq,card_image_of_injOn]
  intro a _ b _ h
  exact Nat.add_left_cancel h

/-- A lower-half selection is the original common translate, restricted to the
weak half AFTER deleting lower endpoints globally. Strong clipping cannot alter it. -/
def weakRows (A : Finset (ZMod M)) (t : ZMod M) (cut T : ℕ) : Finset ℕ :=
  let S := ordinary A t
  (S \ shortLower S T).filter (fun u => u<cut)

/-- Every actual retained weak edge of the original translate has the uniform
rank estimate, in the exact normalized shape needed for both local chords.
No discrepancy, rank, or spacings are hypothesized.  One need only supply the
Singer-size relations a^100=k and a^200/2≤M≤a^200. -/
theorem actual_weak_rank (A : Finset (ZMod M)) (t : ZMod M) (cut : ℕ)
    (hu : ∀ u ∈ A, ∀ v ∈ A, ∀ c ∈ A, ∀ d ∈ A, u≠v → u-v=c-d → u=c)
    {a : ℝ} (ha : 2≤a) (hak : a^100=(A.card:ℝ))
    (hlo : a^200 ≤ 2*(M:ℝ)) (hhi : (M:ℝ)≤a^200)
    {x y : ℕ} (_hx : x∈weakRows A t cut ⌊a^80⌋₊) (hy : y∈weakRows A t cut ⌊a^80⌋₊)
    (hxy : x<y) :
    let d : ℝ := (y-x:ℕ)
    let r : ℝ := ((weakRows A t cut ⌊a^80⌋₊).filter (fun u => x≤u ∧ u<y)).card
    (⌊a⌋₊:ℝ)^2 * |r^2/d - ((A.card:ℝ)/(M:ℝ))^2*d| ≤ 45/a^3 := by
  let T := ⌊a^80⌋₊
  let S := ordinary A t
  let W := weakRows A t cut T
  let B := shortLower S T
  let O := S.filter (fun u => x≤u ∧ u<y)
  let I := W.filter (fun u => x≤u ∧ u<y)
  let d : ℝ := (y-x:ℕ)
  let θ := (A.card:ℝ)/(M:ℝ)
  change (⌊a⌋₊:ℝ)^2 * |(I.card:ℝ)^2/d-θ^2*d|≤_
  have ha' : 0<a := by linarith
  have ha1 : 1≤a := by linarith
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have hmul : a^100*a^100=a^200 := by ring
  have sqcard : a^200=(A.card:ℝ)^2 := by rw [←hak]; ring
  have hdens : M≤A.card^2 := by exact_mod_cast hhi.trans_eq sqcard
  have hpow (n : ℕ) (hn : 0<n) : 2≤a^n := by
    simpa only [pow_one] using (ha.trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ ha1 (show (1:ℕ)≤n by omega))))
  have h150 : a^150≤(M:ℝ) := by
    have h50 := mul_le_mul_of_nonneg_left (hpow 50 (by decide)) (pow_nonneg ha'.le 150)
    nlinarith only [h50,hlo]
  have hB : B.card≤T := shortLower_card S T (fun u hu' v hv c hc e he huv hce heq =>
    (ordinary_diff_inj A t hu hu' hv hc he huv hce heq).1)
  have hW {z : ℕ} (hz : z∈W) : z∈S \ B ∧ z<cut := mem_filter.mp hz
  have hyc := (hW hy).2
  have hIS : I=O \ B := by
    ext u
    simp only [I,W,weakRows,S,O,B,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hm,hb⟩,_⟩,hu⟩
      exact ⟨⟨hm,hu⟩,hb⟩
    · rintro ⟨⟨hm,hu⟩,hb⟩
      exact ⟨⟨⟨hm,hb⟩,by omega⟩,hu⟩
  have hIo : I.card≤O.card := hIS ▸ card_le_card sdiff_subset
  have hOI : O.card≤I.card+T := by
    have h := card_le_card_sdiff_add_card (s:=O) (t:=B)
    rw [←hIS] at h
    omega
  have hyS := (mem_sdiff.mp (hW hy).1).1
  have hyM := (mem_range.mp (mem_filter.mp hyS).1).le
  have heq : O.card=(hits A ((x:ZMod M)-t) (y-x)).card := ordinary_interval_card A t hxy.le hyM
  have hn : y-x≤M := by omega
  have he := scaled_discrepancy A hu hdens ((x:ZMod M)-t) hn ha hak.ge h150 hhi
  rw [←heq] at he
  change |(O.card:ℝ)-d*θ|≤5*a^75 at he
  have hcnt := interval_rank_mul_le W T x y hy (fun u hu' v hv huv =>
    (surviving_spacing (hW hu').1 (mem_sdiff.mp (hW hv).1).1 huv).le)
  change I.card*T≤y-x at hcnt
  have hcnt' : (I.card:ℝ)*(T:ℝ)≤d := by dsimp [d]; exact_mod_cast hcnt
  have hTlo : a^80≤2*(T:ℝ) := by
    have h0 := Nat.lt_floor_add_one (a^80)
    change a^80<(T:ℝ)+1 at h0
    linarith [hpow 80 (by decide)]
  have hThi : (T:ℝ)≤a^80 := Nat.floor_le (by positivity)
  have ha75 := pow_le_pow_right₀ ha1 (show 75≤80 by decide)
  have hrior : (I.card:ℝ)≤(O.card:ℝ) := by exact_mod_cast hIo
  have horir : (O.card:ℝ)≤(I.card:ℝ)+(T:ℝ) := by exact_mod_cast hOI
  have hθ : 0≤θ := div_nonneg (Nat.cast_nonneg _) hM.le
  apply scaled_weak_rank_error ha1 (by dsimp [d]; exact_mod_cast Nat.sub_pos_of_lt hxy)
    (Nat.cast_nonneg _) hθ (Nat.cast_nonneg _) (Nat.floor_le ha'.le)
  · dsimp [θ]
    rw [←hak,div_mul_eq_mul_div,div_le_iff₀ hM,hmul]
    exact hlo
  · linarith [mul_le_mul_of_nonneg_left hTlo (Nat.cast_nonneg I.card : (0:ℝ)≤_)]
  · linarith [(abs_le.mp he).2]
  · linarith [(abs_le.mp he).1]

end Erdos670.R5Clipped
