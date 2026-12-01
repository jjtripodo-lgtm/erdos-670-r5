import R5ExponentialGeometry
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Sym.Sym2
namespace Erdos670.R5Clipped
open Real Finset Set
/-- The same denominator works for a whole cloud, independent of the number of points. -/
noncomputable def gridRound {d:ℕ} (Q:ℕ) (v:EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (⌊(Q:ℝ)*v i+1/2⌋:ℤ)/(Q:ℝ))

theorem gridRound_coordinate {d Q:ℕ} (hQ:0<Q) (v:EuclideanSpace ℝ (Fin d)) (i:Fin d) :
    ∃ z:ℤ, (Q:ℝ)*(gridRound Q v) i = (z:ℝ) ∧ |(gridRound Q v) i-v i|≤1/(2*(Q:ℝ)) := by
  have h:0<(Q:ℝ):=by exact_mod_cast hQ
  let t:ℝ:=(Q:ℝ)*v i+1/2
  have lo:=Int.floor_le t
  have hi:=Int.lt_floor_add_one t
  refine ⟨⌊t⌋,?_,?_⟩
  · change (Q:ℝ)*((⌊t⌋:ℝ)/Q)=⌊t⌋
    field_simp
  · change |(⌊t⌋:ℝ)/Q-v i|≤1/(2*(Q:ℝ))
    rw [abs_le]
    dsimp only [t] at *
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ h]
      field_simp at *
      linarith
    · rw [sub_le_iff_le_add,div_le_iff₀ h]
      field_simp at *
      linarith

theorem gridRound_dist {d Q:ℕ} (hQ:0<Q) (v:EuclideanSpace ℝ (Fin d)) :
    dist (gridRound Q v) v ≤ sqrt d/(2*(Q:ℝ)) := by
  have h:0<(Q:ℝ):=by exact_mod_cast hQ
  have sqs(i:Fin d):dist ((gridRound Q v) i) (v i)^2≤(1/(2*(Q:ℝ)))^2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (gridRound_coordinate hQ v i).choose_spec.2 2
  have ss:=sum_le_sum (s:=univ) (fun i _=>sqs i)
  rw [←EuclideanSpace.dist_sq_eq] at ss
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
  have eq:(sqrt d/(2*(Q:ℝ)))^2=(d:ℝ)*(1/(2*(Q:ℝ)))^2 := by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  exact le_of_sq_le_sq (ss.trans_eq eq.symm) (by positivity)

/-- Four displacement radii, not two, are lost in comparing TWO unordered edge lengths. -/
theorem perturb_pair_length {E:Type*} [PseudoMetricSpace E] {a b c d:E} {ε:ℝ}
    (ac:dist a c≤ε) (bd:dist b d≤ε) : |dist a b-dist c d|≤2*ε := by
  have h:=dist_triangle a c b
  have h':=dist_triangle c d b
  have j:=dist_triangle c a d
  have j':=dist_triangle a b d
  rw [dist_comm d b] at h'
  rw [dist_comm c a] at j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem perturb_length_gap {x y u v ε τ:ℝ} (hu: |x-u|≤ε) (hv: |y-v|≤ε)
    (h:τ+2*ε< |u-v|) : τ< |x-y| := by
  have h0:=abs_sub_le u x v
  have h1:=abs_sub_le x y v
  rw [abs_sub_comm u x] at h0
  linarith

/-- Integer-squared distances on a Q-denominator grid admit this exact polynomial comparison.
The sign guard is necessary because both sides are squared. -/
theorem radical_gap_iff_int {A B Q:ℕ} :
    (Q:ℝ)< |sqrt A-sqrt B| ↔
      (Q:ℤ)^2<(A:ℤ)+B ∧ 4*(A:ℤ)*B<((A:ℤ)+B-(Q:ℤ)^2)^2 := by
  have x:=Real.sq_sqrt (Nat.cast_nonneg A : 0≤(A:ℝ))
  have y:=Real.sq_sqrt (Nat.cast_nonneg B : 0≤(B:ℝ))
  have k:=Real.sqrt_nonneg (A:ℝ)
  have l:=Real.sqrt_nonneg (B:ℝ)
  have poly:(2*sqrt A*sqrt B)^2=4*(A:ℝ)*B:=by rw [mul_pow,mul_pow,x,y];ring
  have eq: |sqrt A-sqrt B|^2=(A:ℝ)+B-2*sqrt A*sqrt B:=by rw [sq_abs];nlinarith
  have non:0≤2*sqrt A*sqrt B:=by positivity
  have first : (Q:ℝ)< |sqrt A-sqrt B| ↔ (Q:ℝ)^2<(A:ℝ)+B-2*sqrt A*sqrt B:=by
    rw [←eq]; exact (sq_lt_sq₀ (Nat.cast_nonneg Q) (abs_nonneg _)).symm
  rw [first]
  constructor
  · intro h
    have i : (Q:ℝ)^2<(A:ℝ)+B:=by linarith
    have g:=pow_lt_pow_left₀ (by linarith : 2*sqrt A*sqrt B<(A:ℝ)+B-(Q:ℝ)^2) non (by decide:0<2).ne'
    rw [poly] at g
    exact ⟨by exact_mod_cast i,by exact_mod_cast g⟩
  · rintro ⟨i,g⟩
    have i' : (Q:ℝ)^2<(A:ℝ)+B:=by exact_mod_cast i
    have g' : 4*(A:ℝ)*B<((A:ℝ)+B-(Q:ℝ)^2)^2:=by exact_mod_cast g
    rw [←poly] at g'
    have z:2*sqrt A*sqrt B<(A:ℝ)+B-(Q:ℝ)^2:=(sq_lt_sq₀ non (by linarith)).mp g'
    linarith
end Erdos670.R5Clipped
