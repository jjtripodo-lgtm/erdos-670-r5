import R5ClippedRows
import R5SortedChart
import R5ScaleBudget
namespace Erdos670.R5Clipped
open Set Real

/-- Explicit nearest lattice point in the mandated signed residue. Ties
are rounded upward; only a ≤m/2 error is used. -/
noncomputable def rowRound (m:ℕ) (j:ℕ) (c:ℝ) : ℤ :=
  j+(m:ℤ)*⌊(c-(j:ℝ))/(m:ℝ)+1/2⌋

theorem row_round_control {m:ℕ} (hm:0<m) (j:ℕ) (c:ℝ) :
    rowRound m j c % (m:ℤ)=(j:ℤ)%(m:ℤ) ∧ |(rowRound m j c:ℝ)-c|≤(m:ℝ)/2 := by
  constructor
  · simp [rowRound,Int.add_emod]
  · have hmp:0<(m:ℝ):=by exact_mod_cast hm
    let y:=(c-(j:ℝ))/(m:ℝ)+1/2
    have l := mul_le_mul_of_nonneg_left (Int.floor_le y) hmp.le
    have r := mul_lt_mul_of_pos_left (Int.lt_floor_add_one y) hmp
    have eq:(m:ℝ)*y=c-(j:ℝ)+m/2 := by unfold y;field_simp
    rw [eq] at l r
    unfold rowRound
    push_cast
    change |(j:ℝ)+(m:ℝ)*(⌊y⌋:ℝ)-c|≤_
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem true_row_schedule {K N m:ℕ} {k:ℝ} (hk:0<k) (hm:0<m)
    (hη:(m:ℝ)/k≤1/10^14) (hK:(K:ℝ)≤5005/10000*k)
    (τ:ℕ→ℝ) (ht:∀ j, j<N → τ j∈Icc (1/2:ℝ) 1)
    (tm:∀ i j, i≤j → j<N → τ i≤τ j) (bin:ℕ→ℕ)
    (binmono:∀ i j, i≤j → j<N → bin i≤bin j)
    (cap:∀ z, ((Finset.range N).filter (fun j=>bin j=z)).card≤m/10000)
    (marks:∀ j,j<N → ((m:ℝ)/(10000*k))*(bin j:ℝ)≤chartPrim (τ j) ∧
      chartPrim (τ j)<((m:ℝ)/(10000*k))*((bin j:ℝ)+1)) :
    let Z := fun j=>rowRound m j (k^2*trueWarp ((m:ℝ)/k) (τ j))
    (∀ j, |(Z j:ℝ)/k^2-trueWarp ((m:ℝ)/k) (τ j)|≤m/(2*k^2)) ∧
    (∀ i j s t:ℕ, i<N → j<N → s<K → t<K → Z i+(m:ℤ)*s=Z j+(m:ℤ)*t → i=j ∧ s=t) := by
  let Z:=fun j=>rowRound m j (k^2*trueWarp ((m:ℝ)/k) (τ j))
  have rd (j) := (row_round_control hm j (k^2*trueWarp ((m:ℝ)/k) (τ j))).2
  have hmp:0<(m:ℝ):=by exact_mod_cast hm
  have hp:=sq_pos_of_pos hk
  have eta:=div_nonneg hmp.le hk.le
  constructor
  · intro j
    change |(Z j:ℝ)/k^2-trueWarp ((m:ℝ)/k) (τ j)|≤_
    rw [show (Z j:ℝ)/k^2-trueWarp ((m:ℝ)/k) (τ j)=((Z j:ℝ)-k^2*trueWarp ((m:ℝ)/k) (τ j))/k^2 by field_simp,
      abs_div,abs_of_nonneg hp.le,div_le_iff₀ hp]
    have e : (m:ℝ)/(2*k^2)*k^2=(m:ℝ)/2 := by field_simp
    rw [e];exact rd j
  · intro i j s t hi hj hs ht' eq
    apply strong_row_key_injective hm Z (fun p _ => (row_round_control hm p _).1) _ hi hj hs ht' eq
    intro u hh
    have hh0 : u<N := by omega
    have ct := chart_stride_of_clipping (J:=10000) (by decide) bin binmono cap (fun j=> chartPrim (τ j)) 0 ((m:ℝ)/(10000*k))
      (by positivity) (fun j h=>by simpa only [zero_add] using marks j h) hh
    have dur := warp_chart_stride eta hη (ht u hh0) (ht (u+m) hh) (tm u _ (Nat.le_add_right ..) hh)
    have cβpos : 0≤9999/10000*cβ := by norm_num [cβ]
    have main := (mul_lt_mul_of_pos_left ct (show 0<9999/10000*cβ by norm_num [cβ])).trans_le dur
    norm_num [cβ] at main
    have main' := mul_lt_mul_of_pos_left main hp
    have mass : (m:ℝ)*(K:ℝ)≤k^2*(9999/10000*(5016/10000)*((m:ℝ)/(10000*k)*(10000-1))) := by
      have b:=mul_le_mul_of_nonneg_left hK hmp.le
      have eq2 : k^2*(9999/10000*(5016/10000)*((m:ℝ)/(10000*k)*(10000-1)))=
            (9999/10000*(5016/10000)*(9999/10000))*((m:ℝ)*k) := by field_simp;ring
      rw [eq2]
      nlinarith only [b,mul_nonneg hmp.le hk.le]
    have hlow := (abs_le.mp (rd (u+m))).1
    have hhigh := (abs_le.mp (rd u)).2
    have oneK : 1≤K := by omega
    have castK : ((K-1:ℕ):ℝ)=(K:ℝ)-1 := by rw [Nat.cast_sub oneK,Nat.cast_one]
    change (Z u:ℤ)+(m:ℤ)*(K-1:ℕ)<Z (u+m)
    have H : (Z u:ℝ)+(m:ℝ)*((K-1:ℕ):ℝ)<(Z (u+m):ℝ) := by
      change _ < (rowRound _ _ _:ℝ)
      rw [castK]
      dsimp only [Z]
      norm_num at mass
      linarith
    exact_mod_cast H

end Erdos670.R5Clipped
