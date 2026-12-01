import R5ElementaryDiscrepancy
import Mathlib.Tactic.Positivity

/-! Quantitative replacement for the Fourier-based weak-rank split in CED #237.
The split d=a^155 is essential when only the elementary discrepancy 5a^75 is used.
Here a=k^(1/100); the actual register stride m=floor a. -/
namespace Erdos670.R5Clipped

theorem scaled_weak_rank_error {a d r θ m : ℝ}
    (ha : 1≤a) (hd : 0<d) (hr : 0≤r) (hθ : 0≤θ) (hm : 0≤m) (hma : m≤a)
    (hdens : θ*a^100≤2) (hshort : r*a^80≤2*d)
    (hupper : r≤θ*d+5*a^75) (hlower : θ*d-r≤6*a^80) :
    m^2 * |r^2/d-θ^2*d| ≤ 45/a^3 := by
  have ha' : 0<a := by linarith
  have hon (u v : ℕ) (huv : u≤v) : a^u≤a^v := pow_le_pow_right₀ ha huv
  have θbound {u : ℕ} (hu : u≤100) : θ*a^u ≤ 2 :=
    (mul_le_mul_of_nonneg_left (hon u 100 hu) hθ).trans hdens
  have θsq : θ^2*a^200 ≤ 4 := by
    have := mul_self_le_mul_self (mul_nonneg hθ (pow_nonneg ha'.le _)) hdens
    nlinarith only [this]
  have hs : a^5 * |r^2-(θ*d)^2| ≤ 45*d := by
    rw [←abs_of_nonneg (pow_nonneg ha'.le 5),←abs_mul,abs_le]
    by_cases h : d≤a^155
    · have hrsq := mul_self_le_mul_self (mul_nonneg hr (pow_nonneg ha'.le _)) hshort
      have step : a^155*(a^5*r^2) ≤ a^155*(4*d) := by
        calc
          _ = (r*a^80)*(r*a^80) := by ring
          _ ≤ _ := hrsq
          _ ≤ a^155*(4*d) := by nlinarith [mul_le_mul_of_nonneg_left h hd.le]
      have rb := (mul_le_mul_iff_right₀ (pow_pos ha' 155)).mp step
      have dθ : a^5*d*θ^2≤4 := by
        calc
          _ ≤ a^5*a^195*θ^2 := by
            gcongr
            exact h.trans (hon 155 195 (by decide))
          _ = θ^2*a^200 := by ring
          _ ≤ 4 := θsq
      have dc := mul_le_mul_of_nonneg_right dθ hd.le
      constructor <;> nlinarith only [rb,dc,hd.le,
        mul_nonneg (pow_nonneg ha'.le 5) (sq_nonneg r),
        mul_nonneg (pow_nonneg ha'.le 5) (sq_nonneg (θ*d))]
    · have hp := mul_self_le_mul_self hr hupper
      have e1 := mul_le_mul_of_nonneg_right (θbound (u:=80) (by decide)) hd.le
      have e2 := mul_le_mul_of_nonneg_right (θbound (u:=85) (by decide)) hd.le
      have hplus : a^5*(r^2-(θ*d)^2)≤45*d := by
        have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg ha'.le 5)
        nlinarith only [hh,e1,le_of_not_ge h]
      refine ⟨?_,hplus⟩
      by_cases hcmp : r≤θ*d
      · have hsum : r+θ*d≤2*(θ*d) := by linarith
        have hprod := mul_le_mul hlower hsum (by positivity : 0≤r+θ*d) (by positivity)
        have hh := mul_le_mul_of_nonneg_left hprod (pow_nonneg ha'.le 5)
        nlinarith only [hh,e2,hd.le]
      · have hh := mul_self_le_mul_self (mul_nonneg hθ hd.le) (le_of_not_ge hcmp)
        nlinarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg ha'.le 5),hd.le]
  have hrw : |r^2/d-θ^2*d| = |r^2-(θ*d)^2|/d := by
    rw [show r^2/d-θ^2*d=(r^2-(θ*d)^2)/d by field_simp]
    rw [abs_div,abs_of_pos hd]
  rw [hrw,le_div_iff₀ (pow_pos ha' 3)]
  rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ hd]
  have msq := mul_self_le_mul_self hm hma
  have hm' := mul_le_mul_of_nonneg_right msq (pow_nonneg ha'.le 3)
  have hm'' := mul_le_mul_of_nonneg_right hm' (abs_nonneg (r^2-(θ*d)^2))
  nlinarith only [hm'',hs]

end Erdos670.R5Clipped
