import R5FullLabelSource
namespace Erdos670.R5Clipped
open Real

/-- All powers in later scaled error estimates are paid by these two
common budgets; no independent limiting assumptions on ranks, m, T or k. -/
structure ScaleBudget (α k M m T:ℝ) : Prop where
  hα : (10:ℝ)^18≤α
  hk : (10:ℝ)^24≤k
  hkm : k^2≤2*M
  hmk : M≤k^2
  hm : 1≤m
  hT : 1≤T
  pk : ∀ j:ℕ, j≤4 → (10:ℝ)^24*m^j≤k
  pt : ∀ j:ℕ, j≤4 → (10:ℝ)^24*m^j≤T
  rk : 45/α^3≤1/10^24

theorem actual_scale_budget {α k M:ℝ} (hα : (10:ℝ)^18≤α) (hk:α^100=k)
    (hl:k^2≤2*M) (hh:M≤k^2) :
    ScaleBudget α k M (⌊α⌋₊:ℝ) (⌊α^80⌋₊:ℝ) := by
  let m : ℝ := ⌊α⌋₊
  let T : ℝ := ⌊α^80⌋₊
  have h₀ : 0≤α := by linarith
  have h₁ : 1≤α := by linarith
  have ha2 := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^18) hα 2
  have ha3 := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^18) hα 3
  have hm1 : 1≤m := by exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr h₁)
  have hm : m≤α := Nat.floor_le h₀
  have hp (j:ℕ) (hj:j≤4) : (10:ℝ)^24*m^j≤α^80/2 := by
    have pj : m^j≤α^j := pow_le_pow_left₀ (by linarith) hm j
    have hj4 := pow_le_pow_right₀ h₁ hj
    have h6 := pow_le_pow_right₀ h₁ (by decide : 6≤80)
    have q := mul_le_mul (show 2*(10:ℝ)^24≤α^2 by linarith) (pj.trans hj4) (pow_nonneg (by linarith) _) (sq_nonneg α)
    nlinarith only [q,h6,show α^2*α^4=α^6 by ring]
  have hk80 := pow_le_pow_right₀ h₁ (by decide : 80≤100)
  have h1 : (10:ℝ)^24≤α^80/2 := by simpa using hp 0 (by decide)
  have hf : α^80<(T:ℝ)+1 := Nat.lt_floor_add_one _
  have hT : α^80/2≤T := by linarith
  refine ⟨hα,by linarith,hl,hh,hm1,by linarith,fun j hj => (hp j hj).trans (by linarith),
    fun j hj => (hp j hj).trans hT,?_⟩
  rw [div_le_iff₀ (pow_pos (by linarith) 3)]
  nlinarith only [ha3]

namespace ScaleBudget
variable {α k M m T:ℝ} (B : ScaleBudget α k M m T)
include B
theorem pos : 0<k ∧ 0<M ∧ 0<m ∧ 0<T := by
  have h := B.hk
  exact ⟨by linarith,by nlinarith only [B.hkm,sq_pos_of_pos (show 0<k by linarith)],by linarith [B.hm],by linarith [B.hT]⟩

theorem eta_tiny : m/k≤1/10^24 := by
  rw [div_le_iff₀ B.pos.1]
  have h := B.pk 1 (by decide)
  rw [pow_one] at h
  linarith

theorem power_k (j:ℕ) (hj:j≤4) : m^j/k≤1/10^24 := by
  apply (div_le_iff₀ B.pos.1).mpr
  linarith [B.pk j hj]

theorem power_T (j:ℕ) (hj:j≤4) : m^j/T≤1/10^24 := by
  apply (div_le_iff₀ B.pos.2.2.2).mpr
  linarith [B.pt j hj]

theorem normalized_round : 0≤m/(2*k^2) ∧ m/(2*k^2)≤m/k := by
  have p:=B.pos
  have hk2 : 0<2*k^2 := by nlinarith only [sq_pos_of_pos p.1]
  refine ⟨div_nonneg p.2.2.1.le hk2.le,?_⟩
  exact div_le_div_of_nonneg_left p.2.2.1.le p.1 (by nlinarith only [B.hk,sq_nonneg (k-1)])

theorem cross_budget {x : ℝ} (hx:0≤x) (hxu:x≤m/k) :
    k^2*(5*(2000000000*(m/k)*x^2+110000*(m/(2*k^2))*x+10*x^3))≤1/10^6 := by
  have p:=B.pos
  obtain ⟨hk0,_,hm0,_⟩ := B.pos
  have h1:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxu 2) (show 0≤2000000000*(m/k) by positivity)
  have h2:=mul_le_mul_of_nonneg_left hxu (show 0≤110000*(m/(2*k^2)) by positivity)
  have h3:=pow_le_pow_left₀ hx hxu 3
  have hle := mul_le_mul_of_nonneg_left (show 5*(2000000000*(m/k)*x^2+110000*(m/(2*k^2))*x+10*x^3)≤
      5*(2000000000*(m/k)*(m/k)^2+110000*(m/(2*k^2))*(m/k)+10*(m/k)^3) by linarith) (sq_nonneg k)
  apply hle.trans
  rw [show k^2*(5*(2000000000*(m/k)*(m/k)^2+110000*(m/(2*k^2))*(m/k)+10*(m/k)^3))=
        5*(2000000010*(m^3/k)+55000*(m^2/k)) by field_simp [p.1.ne'];ring]
  linarith [B.power_k 3 (by decide),B.power_k 2 (by decide)]

end ScaleBudget
end Erdos670.R5Clipped
