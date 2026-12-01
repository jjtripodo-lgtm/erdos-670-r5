import R5LatticeWitness
namespace Erdos670.R5Clipped
open Finset Real Set Filter
/-- Computable, radical-free squared norm of the integer numerator difference. -/
def integerSquare {d:ℕ} (x y:Fin d→ℤ) : ℕ :=
  ∑ a, (x a-y a).natAbs^2

theorem integerSquare_eq {d Q:ℕ} {v w:EuclideanSpace ℝ (Fin d)} {x y:Fin d→ℤ}
    (hx:∀ a, (Q:ℝ)*v a=x a) (hy:∀ a,(Q:ℝ)*w a=y a) :
    (integerSquare x y:ℝ)=(Q:ℝ)^2*(dist v w)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Finset.mul_sum]
  unfold integerSquare
  push_cast
  apply sum_congr rfl
  intro a _
  rw [Real.dist_eq,sq_abs]
  have h:(x a:ℝ)-y a=(Q:ℝ)*(v a-w a):=by rw [←hx,←hy];ring
  simp [sq_abs,h,mul_pow]

theorem integerSquare_root {d Q:ℕ} {v w:EuclideanSpace ℝ (Fin d)} {x y:Fin d→ℤ}
    (hx:∀ a,(Q:ℝ)*v a=x a) (hy:∀ a,(Q:ℝ)*w a=y a) :
    sqrt (integerSquare x y)=(Q:ℝ)*dist v w := by
  rw [integerSquare_eq hx hy,←mul_pow,Real.sqrt_sq (by positivity)]

/-- The actual numerator arrays and their original unordered-pair sign tests.
All fields except the external diameter coefficient are integral. -/
structure BoundedIntegerWitness (d n Q:ℕ) (D:ℝ) where
  coords : Fin n→Fin d→ℤ
  height : ∀ i a, |(coords i a:ℝ)|≤(Q:ℝ)*D
  upper : ∀ i j, (integerSquare (coords i) (coords j):ℝ)≤((Q:ℝ)*D)^2
  lower : ∀ i j, i≠j → Q^2 < integerSquare (coords i) (coords j)
  compare : ∀ i j u v,i≠j→u≠v→s(i,j)≠s(u,v)→
    let a:ℤ:=integerSquare (coords i) (coords j)
    let b:ℤ:=integerSquare (coords u) (coords v)
    (Q:ℤ)^2<a+b ∧ 4*a*b<(a+b-(Q:ℤ)^2)^2

/-- A fixed lattice witness gives a genuine bounded bit certificate: no call to
sine, exponentials, or real-algebraic root isolation is needed to check the data. -/
theorem GridCloud.integer_witness {d n Q:ℕ} {D:ℝ} (C:GridCloud d n Q D) (hQ:0<Q) :
    Nonempty (BoundedIntegerWitness d n Q D) := by
  classical
  let e : Fin n ≃ ↥C.points := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using C.card)).symm
  let f:=fun i:Fin n=>(e i).val
  have hf (i) : f i ∈ C.points := (e i).property
  have fj:Function.Injective f:=by
    intro i j he
    exact e.injective (Subtype.ext he)
  choose Z hl hheight using fun (i:Fin n) (a:Fin d) => C.lattice _ (hf i) a
  have hqr:0<(Q:ℝ):=by exact_mod_cast hQ
  have root (i j:Fin n):sqrt (integerSquare (Z i) (Z j))=(Q:ℝ)*dist (f i) (f j):=integerSquare_root (hl i) (hl j)
  have sqs (i j:Fin n) := integerSquare_eq (hl i) (hl j)
  have hD:0≤D:=Metric.diam_nonneg.trans C.diam
  refine ⟨⟨Z,hheight,?_,?_,?_⟩⟩
  · intro i j
    have h:dist (f i) (f j) ≤ D := (Metric.dist_le_diam_of_mem C.points.finite_toSet.isBounded (hf i) (hf j)).trans C.diam
    rw [sqs,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h _) (sq_nonneg _)
  · intro i j hij
    have h:=C.distinct (f i) (hf i) (f j) (hf j) (fj.ne hij)
    have l: (Q:ℝ)<sqrt (integerSquare (Z i) (Z j)):=by
      rw [root];linarith [mul_lt_mul_of_pos_left h hqr]
    have t: (Q:ℝ)^2<(integerSquare (Z i) (Z j):ℝ):=by
      simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using (sq_lt_sq₀ hqr.le (Real.sqrt_nonneg _)).mpr l
    exact_mod_cast t
  · intro i j u v hij huv hp
    have fp:s(f i,f j)≠s(f u,f v):=fun he => hp (Sym2.map.injective fj he)
    have h:=C.gap (f i) (hf i) (f j) (hf j) (f u) (hf u) (f v) (hf v) (fj.ne hij) (fj.ne huv) fp
    apply radical_gap_iff_int.mp
    rw [root,root,←mul_sub,abs_mul,abs_of_pos hqr]
    linarith [mul_lt_mul_of_pos_left h hqr]

theorem r5_eventually_integer_certificate :
    ∀ᶠ n:ℕ in atTop, Nonempty (BoundedIntegerWitness 5 n 1000000 ((85369/100000)*(n:ℝ)^2)) := by
  filter_upwards [r5_eventually_grid_million] with n ⟨C⟩
  exact C.integer_witness (by decide)
end Erdos670.R5Clipped
