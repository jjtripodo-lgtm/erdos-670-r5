import PrimeNumberTheoremAnd.Wiener
import Mathlib.Algebra.Order.Floor.Semifield

/-! A short-window proof that consumes only weak PNT for ArithmeticFunction.vonMangoldt, not the prime-counting asymptotic:
Singer accepts any prime power. The lower/upper ordinary integer endpoints are genuine. -/
namespace Erdos670.R5Clipped
open Finset Filter Real ArithmeticFunction

theorem eventual_pp_integer_window : ∀ᶠ L:ℕ in atTop,
    ∃ q:ℕ, IsPrimePow q ∧ L≤q ∧ q+1≤L+L/10000 := by
  have H := (Metric.tendsto_nhds.mp WeakPNT) (1/1000000) (by norm_num)
  obtain ⟨N,P⟩:=eventually_atTop.mp H
  rw [eventually_atTop]
  refine ⟨max N 1000000,?_⟩
  intro L hL
  let U:=L+L/10000
  have hN := (le_max_left _ _).trans hL
  have hl := (le_max_right _ _).trans hL
  have hLU:L≤U:=Nat.le_add_right ..
  have hLpos : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hUpos:0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have lP:=P L hN
  have uP:=P U (hN.trans hLU)
  rw [Real.dist_eq,abs_lt] at lP uP
  have l : cumsum ArithmeticFunction.vonMangoldt L<(1+1/1000000)*(L:ℝ) := (div_lt_iff₀ hLpos).mp (by linarith [lP.2])
  have u : (1-1/1000000)*(U:ℝ)<cumsum ArithmeticFunction.vonMangoldt U := (lt_div_iff₀ hUpos).mp (by linarith [uP.1])
  have bal : (L:ℝ)-10000≤10000*((L/10000:ℕ):ℝ) := by
    have : L≤10000*(L/10000)+10000 := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast this)
  have hU : (U:ℝ)=(L:ℝ)+(L/10000:ℕ):=by dsimp [U];push_cast;rfl
  have hLr : (1000000:ℝ)≤(L:ℝ):=by exact_mod_cast hl
  have inc:cumsum ArithmeticFunction.vonMangoldt L<cumsum ArithmeticFunction.vonMangoldt U:=by linarith
  have diff : cumsum ArithmeticFunction.vonMangoldt U-cumsum ArithmeticFunction.vonMangoldt L=∑ q∈Finset.Ico L U,ArithmeticFunction.vonMangoldt q := (Finset.sum_Ico_eq_sub _ hLU).symm
  have pos:0<∑ q∈Finset.Ico L U,ArithmeticFunction.vonMangoldt q:=diff ▸ sub_pos.mpr inc
  by_contra! hno
  have zero : ∑ q∈Finset.Ico L U,ArithmeticFunction.vonMangoldt q=0 := sum_eq_zero fun q hq=>by
    apply vonMangoldt_eq_zero_iff.mpr
    intro pp
    obtain ⟨lq,qu⟩:=Finset.mem_Ico.mp hq
    have := hno q pp lq
    omega
  linarith

/-- Scaled window as used by the actual 0.9894-retention model. For each large n,
the same q pays the Singer onset, lower surviving count, and upper-diameter ratio. -/
theorem eventual_density_window : ∀ᶠ n:ℕ in atTop, ∃ q:ℕ, IsPrimePow q ∧ (10^18)^100≤q+1 ∧
    (n:ℝ)≤9894/10000*((q:ℝ)+1) ∧ (q:ℝ)+1≤10002/10000*((n:ℝ)/(9894/10000)) := by
  obtain ⟨N,P⟩:=eventually_atTop.mp eventual_pp_integer_window
  rw [eventually_atTop]
  refine ⟨max (max N ((10^18)^100)) 1000000,?_⟩
  intro n hn
  let X:ℝ:=(n:ℝ)/(9894/10000)
  let L:=⌈X⌉₊
  have hX:0≤X:=by unfold X;positivity
  have lower:X≤(L:ℝ):=Nat.le_ceil _
  have upper:(L:ℝ)<X+1:=Nat.ceil_lt_add_one hX
  have nX:(n:ℝ)≤X:=by unfold X;linarith [Nat.cast_nonneg n (α:=ℝ)]
  have nL:n≤L:=by exact_mod_cast nX.trans lower
  have ns:= (le_max_left _ _).trans hn
  obtain ⟨q,hq,lq,qu⟩:=P L (((le_max_left _ _).trans ns).trans nL)
  have big : (10^18)^100≤q+1:=((le_max_right _ _).trans ns).trans (nL.trans (lq.trans (Nat.le_succ q)))
  have lq' : (L:ℝ)≤(q:ℝ):=by exact_mod_cast lq
  have qu' : (q:ℝ)+1≤(L:ℝ)+(L/10000:ℕ):=by exact_mod_cast qu
  have floor : 10000*((L/10000:ℕ):ℝ)≤(L:ℝ) := by exact_mod_cast (show 10000*(L/10000)≤L from Nat.mul_div_le L 10000)
  have large:(1000000:ℝ)≤(n:ℝ):=by exact_mod_cast (le_max_right _ _).trans hn
  refine ⟨q,hq,big,?_,?_⟩
  · dsimp [X] at lower;linarith
  · change (q:ℝ)+1≤10002/10000*X
    linarith
end Erdos670.R5Clipped
