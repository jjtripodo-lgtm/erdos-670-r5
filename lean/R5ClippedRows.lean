import R5RankRegister
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite sorted occupancy → chart stride → rounded signed keys.
The hypotheses use the actual retained bin-cardinality, not a stride oracle. -/
namespace Erdos670.R5Clipped

theorem step_of_bin_occupancy {N cap : ℕ} {B : ℕ → ℕ}
    (hmono : ∀ a b, a ≤ b → b < N → B a ≤ B b)
    (hcap : ∀ z, ((Finset.range N).filter (fun i => B i = z)).card ≤ cap)
    {i : ℕ} (hi : i+cap<N) : B i < B (i+cap) := by
  by_contra! hn
  have hs : Finset.Icc i (i+cap) ⊆ (Finset.range N).filter (fun j => B j=B i) := by
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      le_antisymm ((hmono j _ hr hi).trans hn) (hmono i j hl (by omega))⟩
  have hc := (Finset.card_le_card hs).trans (hcap (B i))
  rw [Nat.card_Icc] at hc
  omega

/-- All selected chart marks lie inside their respective half-open bins.
Clipping forces a strict lower bound on the true coordinate increment. -/
theorem chart_stride_of_clipping {N J m : ℕ} (hJ : 0<J) (B : ℕ → ℕ)
    (hmono : ∀ a b, a ≤ b → b<N → B a ≤ B b)
    (hcap : ∀ z, ((Finset.range N).filter (fun j => B j=z)).card ≤ m/J)
    (W : ℕ → ℝ) (a b : ℝ) (hb : 0≤b)
    (hmarks : ∀ j, j<N → a+b*(B j:ℝ) ≤ W j ∧ W j < a+b*((B j:ℝ)+1))
    {j : ℕ} (hj : j+m<N) : b*((J:ℝ)-1) < W (j+m)-W j := by
  have h := clipped_rank_stride hJ hmono (fun _ hi => step_of_bin_occupancy hmono hcap hi) j hj
  have realh : (B j:ℝ)+(J:ℝ)≤(B (j+m):ℝ) := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left realh hb
  obtain ⟨_,hhi⟩ := hmarks j (by omega)
  obtain ⟨hlo,_⟩ := hmarks (j+m) hj
  linarith

/-- Exact clipped-chart register theorem. The tolerance m/2 permits either
choice in a nearest-residue tie; the strict physical chart stride prevents alias. -/
theorem key_injective_of_clipped_chart {N K m J : ℕ} (hm : 0<m) (hJ : 0<J)
    (B : ℕ → ℕ) (W : ℕ → ℝ) (Z : ℕ → ℤ) (a b : ℝ) (hb : 0≤b)
    (hmono : ∀ i j, i≤j → j<N → B i≤B j)
    (hcap : ∀ z, ((Finset.range N).filter (fun j => B j=z)).card ≤ m/J)
    (hmarks : ∀ j, j<N → a+b*(B j:ℝ) ≤ W j ∧ W j < a+b*((B j:ℝ)+1))
    (hwidth : (m:ℝ)*(K:ℝ) ≤ b*((J:ℝ)-1))
    (hround : ∀ j, j<N → |(Z j:ℝ)-W j| ≤ (m:ℝ)/2)
    (hres : ∀ j, j<N → Z j % (m:ℤ) = (j:ℤ) % (m:ℤ))
    {i j s t : ℕ} (hi : i<N) (hj : j<N) (hs : s<K) (ht : t<K)
    (hkey : Z i+(m:ℤ)*s=Z j+(m:ℤ)*t) : i=j ∧ s=t := by
  apply strong_row_key_injective hm Z hres _ hi hj hs ht hkey
  intro u hu
  have h := chart_stride_of_clipping hJ B hmono hcap W a b hb hmarks hu
  have h0 := (abs_le.mp (hround u (by omega))).2
  have h1 := (abs_le.mp (hround (u+m) hu)).1
  have hk : (0:ℕ)<K := by omega
  have hkr : ((K-1:ℕ):ℝ) = (K:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤K),Nat.cast_one]
  have hreal : (Z u:ℝ)+(m:ℝ)*((K-1:ℕ):ℝ) < (Z (u+m):ℝ) := by
    rw [hkr]
    linarith
  exact_mod_cast hreal

end Erdos670.R5Clipped
