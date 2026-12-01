import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Concavity, stronger than endpoint minima, for the genuine warped-density
slope in CED #243. Constants below are exact terminating rationals. -/
namespace Erdos670.R5Clipped
open Real Set
noncomputable def warpedSlope (A B H c w : ℝ) (t : ℝ) :=
  H*cos (c+w*t)/(A+B*sin (c+w*t))

/-- The second derivative of H cosθ/(A+B sinθ) has numerator
Hw²cosθ (−A²+AB sinθ+2B²). A>2B makes it nonpositive on the entire cosine-positive arc. -/
theorem warpedSlope_concave {A B H c w u v : ℝ} (hB : 0≤B) (hA : 2*B<A) (hH : 0≤H)
    (hc : ∀ t∈Icc u v, 0≤cos (c+w*t)) :
    ConcaveOn ℝ (Icc u v) (warpedSlope A B H c w) := by
  let θ := fun t:ℝ => c+w*t
  let D := fun t:ℝ => A+B*sin (θ t)
  let Q := fun t:ℝ => -A*sin (θ t)-B
  let F1 := fun t:ℝ => H*w*Q t/(D t)^2
  let F2 := fun t:ℝ => H*w^2*cos (θ t)*(-A^2+A*B*sin (θ t)+2*B^2)/(D t)^3
  have hden (t : ℝ) : 0<D t := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (θ t)) hB]
  have ht (t : ℝ) : HasDerivAt θ w t := by
    simpa only [θ,mul_one,id_eq] using! (((hasDerivAt_id t).const_mul w).const_add c)
  have hs (t : ℝ) := (Real.hasDerivAt_sin (θ t)).comp t (ht t)
  have hcs (t : ℝ) := (Real.hasDerivAt_cos (θ t)).comp t (ht t)
  have hd (t : ℝ) : HasDerivAt D (B*(cos (θ t)*w)) t :=
    ((hs t).const_mul B).const_add A
  have hq (t : ℝ) : HasDerivAt Q ((-A)*(cos (θ t)*w)) t :=
    ((hs t).const_mul (-A)).sub_const B
  have h1 (t : ℝ) : HasDerivAt (warpedSlope A B H c w) (F1 t) t := by
    convert! ((hcs t).const_mul H).div (hd t) (hden t).ne' using 1
    dsimp only [F1]
    congr 1
    dsimp [Q,D]
    linear_combination H*w*B*(Real.sin_sq_add_cos_sq (θ t))
  have h2 (t : ℝ) : HasDerivAt F1 (F2 t) t := by
    convert! ((hq t).const_mul (H*w)).div ((hd t).pow 2) (pow_ne_zero 2 (hden t).ne') using 1
    dsimp [F2,Q]
    field_simp [(hden t).ne']
    dsimp [D]
    ring
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=F1) (f'':=F2) (convex_Icc _ _)
    (fun t _ => (h1 t).continuousAt.continuousWithinAt)
    (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => (h2 t).hasDerivWithinAt)
  intro t h
  have hAB : 0≤A*B := mul_nonneg (by linarith) hB
  have hsign : -A^2+A*B*sin (θ t)+2*B^2≤0 := by
    have hs' := mul_le_mul_of_nonneg_left (Real.sin_le_one (θ t)) hAB
    nlinarith [mul_nonneg (show 0≤A+B by linarith) (show 0≤A-2*B by linarith)]
  dsimp only [F2]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hH (sq_nonneg _)) (hc t (interior_subset h))) hsign)
      (pow_nonneg (hden t).le _)

noncomputable def cR : ℝ := 49848/100000
noncomputable def cP : ℝ := 34336/100000
noncomputable def cC : ℝ := 12/1000
noncomputable def ch : ℝ := 66459/100000
noncomputable def cγ : ℝ := 1002/1000
noncomputable def cβ : ℝ := 5016/10000
noncomputable def cω : ℝ := 24575/10000
noncomputable def cφ : ℝ := -36611/100000
noncomputable def cA := 2*cR^2+cP^2+cC^2+ch^2
noncomputable def cB := 2*cR*cP
noncomputable def cH := cB*cω*ch/(cγ*cβ)
noncomputable def cΘ (t : ℝ) := (cφ-cω*(3/4))+cω*t
noncomputable def densitySlope := warpedSlope cA cB cH (cφ-cω*(3/4)) cω
noncomputable def density (t : ℝ) := min 1 (densitySlope t)

theorem density_concave : ConcaveOn ℝ (Icc (1/2:ℝ) 1) density := by
  have hD : ConcaveOn ℝ (Icc (1/2:ℝ) 1) densitySlope := by
    apply warpedSlope_concave
    · norm_num [cB,cR,cP]
    · norm_num [cA,cB,cR,cP,cC,ch]
    · norm_num [cH,cB,cω,ch,cγ,cβ,cR,cP]
    · intro t ht
      apply Real.cos_nonneg_of_mem_Icc
      obtain ⟨hl,hr⟩ := ht
      dsimp only [cφ,cω]
      constructor <;> linarith [Real.pi_gt_three]
  exact (concaveOn_const (c:=1) (convex_Icc (1/2:ℝ) 1)).inf hD

end Erdos670.R5Clipped
