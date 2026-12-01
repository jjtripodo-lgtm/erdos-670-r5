import R5DifferenceSetClipping
import Mathlib.Data.ZMod.Basic

/-! Fourier-free moving-window bound: a short cyclic window is sparse by Sidon,
and one of a block of distinct shifts lies within the global variance budget. -/
namespace Erdos670.R5Clipped
open Finset
variable {M : ℕ}

/-- Ordinary offsets with genuine cyclic membership; wraparound is automatic. -/
def hits (A : Finset (ZMod M)) (z : ZMod M) (h : ℕ) : Finset ℕ :=
  (range h).filter (fun i => z+(i:ZMod M)∈A)

def window (z : ZMod M) (h : ℕ) : Finset (ZMod M) :=
  (range h).image (fun i : ℕ => z+(i:ZMod M))

private theorem pos_inj (z : ZMod M) {h : ℕ} (hh : h≤M) :
    Set.InjOn (fun i : ℕ => z+(i:ZMod M)) (range h : Finset ℕ) := by
  intro a ha b hb he
  have e := congrArg ZMod.val (add_left_cancel he)
  rw [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hh),
    ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hh)] at e
  exact e

theorem window_card (z : ZMod M) {h : ℕ} (hh : h≤M) : (window z h).card=h := by
  rw [window,card_image_of_injOn (pos_inj z hh),card_range]

/-- Every short window has at most 1+sqrt(2h) marks, for every cyclic start.
The off-diagonal ordered differences inject into a linear range of size 2h. -/
theorem short_window_card (A : Finset (ZMod M))
    (huniq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a≠b → a-b=c-d → a=c)
    (z : ZMod M) {h : ℕ} (hh : h≤M) :
    ((hits A z h).card:ℝ) ≤ 1+Real.sqrt (2*(h:ℝ)) := by
  let B := hits A z h
  let φ : ℕ×ℕ → ℕ := fun q => h+q.1-q.2
  have hB {u : ℕ} (hu : u∈B) : u<h ∧ z+(u:ZMod M)∈A := by
    simpa [B,hits] using hu
  have him : Set.MapsTo φ (B.offDiag: Set (ℕ×ℕ)) (range (2*h):Finset ℕ) := by
    intro q hq
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hq
    have := (hB ha).1
    dsimp [φ]
    apply mem_range.mpr
    omega
  have hinj : Set.InjOn φ (B.offDiag:Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb,hab'⟩ := mem_offDiag.mp hab
    obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hcd
    obtain ⟨hal,ham⟩ := hB ha
    obtain ⟨hbl,hbm⟩ := hB hb
    obtain ⟨hcl,hcm⟩ := hB hc
    obtain ⟨hdl,hdm⟩ := hB hd
    change h+a-b=h+c-d at he
    have eqn : a+d=c+b := by omega
    have hin := pos_inj z hh
    have hz : z+(a:ZMod M)≠z+(b:ZMod M) := fun k =>
      hab' (hin (mem_range.mpr hal) (mem_range.mpr hbl) k)
    have hz' : (a:ZMod M)+(d:ZMod M)=(c:ZMod M)+(b:ZMod M) := by rw [←Nat.cast_add,←Nat.cast_add,eqn]
    have hac := huniq _ ham _ hbm _ hcm _ hdm hz (by
      rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr hz')
    have hac' := hin (mem_range.mpr hal) (mem_range.mpr hcl) hac
    have hbd : b=d := by omega
    exact Prod.ext hac' hbd
  have hcount := card_le_card_of_injOn φ him hinj
  rw [offDiag_card,card_range] at hcount
  change (B.card:ℝ)≤_
  by_cases hn : B.card=0
  · rw [hn,Nat.cast_zero]; positivity
  · have hnle : B.card ≤ B.card*B.card := by
      calc
        _ = B.card*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hreal : (B.card:ℝ)*(B.card:ℝ)-(B.card:ℝ)≤2*(h:ℝ) := by
      rw [←Nat.cast_mul,←Nat.cast_sub hnle]
      exact_mod_cast hcount
    have hnreal : 1≤(B.card:ℝ) := by exact_mod_cast (show 1≤B.card by omega)
    have hs := Real.sq_sqrt (show (0:ℝ)≤2*(h:ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (2*(h:ℝ)),sq_nonneg ((B.card:ℝ)-1)]

private theorem hits_sum (A : Finset (ZMod M)) (z : ZMod M) (h : ℕ) :
    ((hits A z h).card:ℝ) = ∑ i ∈ range h, if z+(i:ZMod M)∈A then (1:ℝ) else 0 := by
  exact (Finset.sum_boole _ _).symm

/-- Discrete moving-window identity (all four windows are from one ruler). -/
theorem moving_window (A : Finset (ZMod M)) (z : ZMod M) (n j : ℕ) :
    ((hits A (z+j) n).card:ℝ) - (hits A z n).card =
      (hits A (z+n) j).card-(hits A z j).card := by
  simp_rw [hits_sum]
  let f : ℕ → ℝ := fun i => if z+(i:ZMod M)∈A then 1 else 0
  have a := sum_range_add f j n
  have b := sum_range_add f n j
  rw [Nat.add_comm j n] at a
  simp only [f,Nat.cast_add,←add_assoc] at a b
  linarith

theorem translated_window_count (A : Finset (ZMod M)) (z t : ZMod M) {n : ℕ} (hn : n≤M) :
    (translatedCount A (window z n) t:ℝ) = (hits A (z-t) n).card := by
  unfold translatedCount
  rw [←Finset.sum_boole,hits_sum,window,sum_image (pos_inj z hn)]
  apply sum_congr rfl
  intro i _
  rw [show z+(i:ZMod M)-t=z-t+i by abel]

/-- Exact uniform discrepancy, with an arbitrary averaging scale H: genuine
cyclic starts, every interval length 0≤n≤M, no Fourier estimate. -/
theorem elementary_discrepancy [NeZero M] (A : Finset (ZMod M))
    (huniq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a≠b → a-b=c-d → a=c)
    (hd : M≤A.card^2) (z : ZMod M) {n H : ℕ} (hn : n≤M) (hH : 0<H) (hHM : H≤M) :
    let μ := (n:ℝ)*((A.card:ℝ)/(M:ℝ))
    |((hits A z n).card:ℝ)-μ| ≤ 1+Real.sqrt (2*(H:ℝ)) + Real.sqrt ((M:ℝ)*μ/H) := by
  let μ := (n:ℝ)*((A.card:ℝ)/(M:ℝ))
  change |((hits A z n).card:ℝ)-μ|≤_
  have hv := translated_bin_variance A (window z n) huniq (by simpa only [ZMod.card] using hd)
  simp only [ZMod.card,window_card z hn] at hv
  let f : ZMod M → ℝ := fun t => (translatedCount A (window z n) t:ℝ)-μ
  change ∑ t, (f t)^2 ≤ (M:ℝ)*μ at hv
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hμ : 0≤μ := by dsimp [μ]; positivity
  let U := window (0:ZMod M) H
  have hU : U.card=H := window_card _ hHM
  have hsmall : ∃ t∈U, (f t)^2 ≤ (M:ℝ)*μ/H := by
    by_contra! h
    have hne : U.Nonempty := card_pos.mp (by omega)
    have lt := sum_lt_sum_of_nonempty hne h
    have ub := (sum_le_univ_sum_of_nonneg (s:=U) (fun t => sq_nonneg (f t))).trans hv
    simp only [sum_const,nsmul_eq_mul,hU] at lt
    have he : (H:ℝ)*((M:ℝ)*μ/H)=(M:ℝ)*μ := by field_simp
    linarith
  obtain ⟨t,ht,hft⟩ := hsmall
  obtain ⟨j,hj,htj⟩ := mem_image.mp ht
  simp only [zero_add] at htj
  subst t
  have hjH := mem_range.mp hj
  have hhj := hjH.le.trans hHM
  have hdif := moving_window A (z-(j:ZMod M)) n j
  rw [sub_add_cancel] at hdif
  have us := short_window_card A huniq (z-(j:ZMod M)+n) hhj
  have vs := short_window_card A huniq (z-(j:ZMod M)) hhj
  have high : Real.sqrt (2*(j:ℝ)) ≤ Real.sqrt (2*(H:ℝ)) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (Nat.mul_le_mul_left 2 hjH.le)
  have hdif' : |((hits A z n).card:ℝ)-(hits A (z-(j:ZMod M)) n).card|≤
      1+Real.sqrt (2*(H:ℝ)) := by
    rw [hdif,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (hits A (z-(j:ZMod M)+n) j).card,
      Nat.cast_nonneg (α:=ℝ) (hits A (z-(j:ZMod M)) j).card]
  have hfar : |(f (j:ZMod M))| ≤ Real.sqrt ((M:ℝ)*μ/H) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [sq_abs] using hft
  dsimp only [f] at hfar
  rw [translated_window_count A z _ hn] at hfar
  exact (abs_sub_le _ ((hits A (z-(j:ZMod M)) n).card:ℝ) _).trans (add_le_add hdif' hfar)

/-- Selecting the actual integer averaging length floor(a^150), where
k=a^100, yields a uniform O(k^(3/4)) bound sufficient for the weak ranks. -/
theorem scaled_discrepancy [NeZero M] (A : Finset (ZMod M))
    (huniq : ∀ u ∈ A, ∀ v ∈ A, ∀ c ∈ A, ∀ d ∈ A, u≠v → u-v=c-d → u=c)
    (hd : M≤A.card^2) (z : ZMod M) {n : ℕ} (hn : n≤M)
    {a : ℝ} (ha : 2≤a) (hk : (A.card:ℝ)≤a^100) (hl : a^150≤(M:ℝ))
    (hu : (M:ℝ)≤a^200) :
    |((hits A z n).card:ℝ)-(n:ℝ)*((A.card:ℝ)/(M:ℝ))| ≤ 5*a^75 := by
  let H := ⌊a^150⌋₊
  have hapos : 0<a := by linarith
  have hg : (2:ℝ)≤a^150 := (by
    calc
      (2:ℝ) ≤ 2^150 := by norm_num
      _ ≤ a^150 := pow_le_pow_left₀ (by norm_num) ha _)
  have hH : 0<H := Nat.floor_pos.mpr (by linarith)
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have Hle : (H:ℝ)≤a^150 := Nat.floor_le (by positivity)
  have Hge : a^150≤2*(H:ℝ) := by
    have h0 := Nat.lt_floor_add_one (a^150)
    change a^150<(H:ℝ)+1 at h0
    have h1 : 1≤(H:ℝ) := by exact_mod_cast hH
    linarith
  have HH : H≤M := by exact_mod_cast (Hle.trans hl)
  have hM : 0<(M:ℝ) := by exact_mod_cast (NeZero.pos M)
  have hb := elementary_discrepancy A huniq hd z hn hH HH
  dsimp only at hb
  have hrn : (n:ℝ)≤(M:ℝ) := by exact_mod_cast hn
  have hμ : (n:ℝ)*((A.card:ℝ)/(M:ℝ))≤a^100 := by
    calc
      _ ≤ (M:ℝ)*((A.card:ℝ)/(M:ℝ)) :=
        mul_le_mul_of_nonneg_right hrn (by positivity)
      _ = (A.card:ℝ) := by field_simp
      _ ≤ _ := hk
  have hx : (M:ℝ)*((n:ℝ)*((A.card:ℝ)/(M:ℝ)))/(H:ℝ)≤2*a^150 := by
    apply (div_le_iff₀ hHr).mpr
    calc
      _ ≤ a^200 * a^100 := mul_le_mul hu hμ (by positivity) (by positivity)
      _ = a^150*a^150 := by ring
      _ ≤ a^150*(2*(H:ℝ)) := mul_le_mul_of_nonneg_left Hge (by positivity)
      _ = _ := by ring
  have hs0 : Real.sqrt (2*(H:ℝ))≤2*a^75 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc
      _ ≤ 2*a^150 := by linarith
      _ ≤ (2*a^75)^2 := by nlinarith [sq_nonneg (a^75)]
  have hs1 : Real.sqrt ((M:ℝ)*((n:ℝ)*((A.card:ℝ)/(M:ℝ)))/(H:ℝ))≤2*a^75 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc
      _ ≤ 2*a^150 := hx
      _ ≤ (2*a^75)^2 := by nlinarith [sq_nonneg (a^75)]
  linarith [one_le_pow₀ (by linarith : 1≤a) (n:=75)]

end Erdos670.R5Clipped
