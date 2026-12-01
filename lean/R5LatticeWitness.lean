import R5CloudTransfer
import R5NativePointBounds
import R5AllCardinalities
namespace Erdos670.R5Clipped
open Real Filter Set
/-- Quantization tradeoff. The cap is measured against the *requested* n², not
against the full prime power size. Every integer coordinate relative to one
lattice origin is bounded by Q times this same cap. -/
theorem eventual_fixed_grid {Q:ℕ} (hQ:0<Q) {σ ε cap:ℝ} (hσ:0<σ)
    (hε:sqrt 5/(2*Q)≤ε) (hs:1+4*ε≤σ*(100097/100000))
    (limit:σ*(836137/1000000)*(10002/9894)^2<cap) :
    ∀ᶠ n:ℕ in atTop, Nonempty (GridCloud 5 n Q (cap*(n:ℝ)^2)) := by
  let Δ:=cap-σ*(836137/1000000)*(10002/9894)^2
  have dpos:0<Δ:=sub_pos.mpr limit
  obtain ⟨N,hN⟩:=exists_nat_gt (2*ε/Δ)
  filter_upwards [eventual_density_window,eventually_ge_atTop (max N 1)] with n hw hn
  obtain ⟨q,hq,big,lo,hi⟩:=hw
  let M:ℕ:=q^2+q+1
  let k:ℝ:=(q:ℝ)+1
  let α:=k^((100:ℝ)⁻¹)
  let m:=⌊α⌋₊
  let T:=⌊α^80⌋₊
  obtain ⟨B,⟨R⟩⟩:=genuine_register hq big
  change ScaleBudget α k M m T at B
  change TrueRegister M m T k α at R
  obtain ⟨dist,gap⟩:=all_native_point_bounds B R
  have count : n≤Fintype.card R.V:=by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast lo.trans R.mass
  have one:1≤n:=(le_max_right _ _).trans hn
  have npos:0<Fintype.card R.V:=by omega
  obtain ⟨i₀⟩:=Fintype.card_pos_iff.mp npos
  obtain ⟨C⟩:=round_index_cloud (σ:=σ) i₀ R.V5 hQ hσ (by simpa only [Nat.cast_ofNat] using hε)
    (by positivity) dist gap hs
  have hn₀:0≤(n:ℝ):=Nat.cast_nonneg _
  have hn1:1≤(n:ℝ):=by exact_mod_cast one
  have width:k≤10002/9894*(n:ℝ):=by dsimp [k];linarith
  have bound:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B.pos.1.le width 2)
    (show 0≤σ*(836137/1000000) by positivity)
  have above : 2*ε<Δ*(n:ℝ)^2:=by
    have nN : (N:ℝ)≤(n:ℝ):=by exact_mod_cast (le_max_left _ _).trans hn
    have hn' : 2*ε/Δ<(n:ℝ):=hN.trans_le nN
    have t := (div_lt_iff₀ dpos).mp hn'
    nlinarith only [t,mul_nonneg dpos.le (mul_nonneg hn₀ (sub_nonneg.mpr hn1))]
  apply C.subset count
  dsimp only [Δ] at above
  nlinarith only [bound,above]

/-- Stronger than .855, with coordinates on a fixed one-millionth grid,
bounded integer numerators, strictly >1 gaps, at *every* sufficiently large n. -/
theorem r5_eventually_grid_million :
    ∀ᶠ n:ℕ in atTop, Nonempty (GridCloud 5 n 1000000 ((85369/100000)*(n:ℝ)^2)) := by
  apply eventual_fixed_grid (σ:=99904/100000) (ε:=112/100000000) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
  have h:sqrt 5≤224/100:=Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  norm_num;linarith

/-- Coarse universal denominator 27 still disproves the fixed-dimension lower bound. -/
theorem r5_eventually_grid_27 :
    ∀ᶠ n:ℕ in atTop, Nonempty (GridCloud 5 n 27 ((996/1000)*(n:ℝ)^2)) := by
  apply eventual_fixed_grid (σ:=1165/1000) (ε:=4141/100000) (by decide) (by norm_num) _ (by norm_num) (by norm_num)
  have h:sqrt 5≤223614/100000:=Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  norm_num;linarith
end Erdos670.R5Clipped
