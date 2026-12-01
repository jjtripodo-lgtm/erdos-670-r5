import R5ScaleBudget
import R5LocalProfile
import R5WeakNormalJet
namespace Erdos670.R5Clipped
open Set Real

/-- Perturb one real coordinate before taking a squared Euclidean norm. -/
theorem square_error {x y A B:ℝ} (ha : |x-y|≤A) (hb:|y|≤B) :
    |x^2-y^2|≤2*A*B+A^2 := by
  have a0 := (abs_nonneg _).trans ha
  have h := mul_le_mul ha hb (abs_nonneg _) a0
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hsq
  rw [←abs_mul] at h
  have eq : x^2-y^2=2*((x-y)*y)+(x-y)^2 := by ring
  rw [eq]
  have hh := abs_add_le (2*((x-y)*y)) ((x-y)^2)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (x-y))] at hh
  linarith

/-- Divide a squared error by the *lower bound on the actual occupied difference*,
not by an independently postulated uniform positive minimum. -/
theorem length_error_of_square {p q d e:ℝ} (hp:0≤p) (hd:0<d) (hq:d≤q)
    (he:|p^2-q^2|≤e*d) : |p-q|≤e := by
  have hh := sqrt_error_mul (sq_nonneg p) (hd.le.trans hq)
  rw [sqrt_sq hp] at hh
  exact (mul_le_mul_iff_left₀ hd).mp ((mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans (hh.trans he))

theorem weak_square_budget {α k M m T d r:ℝ} (B : ScaleBudget α k M m T)
    (hd:T≤d) (hr:r*T≤d) :
    10000*(45/α^3)*d + 10^9*m^3*r+10^13*m^4≤(1/10^6)*d := by
  have td:=B.pos.2.2.2.le.trans hd
  have h3 := (div_le_iff₀ B.pos.2.2.2).mp (B.power_T 3 (by decide))
  have h4 := (div_le_iff₀ B.pos.2.2.2).mp (B.power_T 4 (by decide))
  have hh : m^3*r≤(1/10^24)*d := by
    by_cases hr0 : 0≤r
    · nlinarith only [mul_le_mul_of_nonneg_right h3 hr0,hr]
    · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg B.pos.2.2.1.le _) (le_of_not_ge hr0)).trans (by positivity)
  have hj := mul_le_mul_of_nonneg_right B.rk td
  linarith

theorem strong_square_budget {α k M m T d:ℝ} (B:ScaleBudget α k M m T) (hd:T≤d) :
    10^6*m^2*(k/M)*d+10^7*m^2≤(1/10^6)*d := by
  have p := B.pos
  have hd0 := p.2.2.2.le.trans hd
  have dk : k/M≤2/k := by rw [div_le_div_iff₀ p.2.1 p.1]; nlinarith only [B.hkm]
  have pp := mul_le_mul_of_nonneg_left dk (sq_nonneg m)
  have m2 : m^2*(k/M)≤2/10^24 := by
    rw [show m^2*(2/k)=2*(m^2/k) by ring] at pp
    linarith [B.power_k 2 (by decide)]
  have dd := mul_le_mul_of_nonneg_right m2 hd0
  have h2 := (div_le_iff₀ p.2.2.2).mp (B.power_T 2 (by decide))
  nlinarith only [dd,h2,hd,hd0]

end Erdos670.R5Clipped
