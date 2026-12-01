import R5UniformGrid
namespace Erdos670.R5Clipped
open Finset Real Set
/-- A finite affine-grid cloud. Fields are the actual Metric.diam and a strict
version of the original four-point Sym2 comparison. The integer coordinates
are bounded after translating one site to the origin. -/
structure GridCloud (d n Q:ℕ) (D:ℝ) where
  points : Finset (EuclideanSpace ℝ (Fin d))
  card : points.card=n
  diam : Metric.diam (points:Set (EuclideanSpace ℝ (Fin d)))≤D
  lattice : ∀ v∈points,∀ i:Fin d, ∃ z:ℤ, (Q:ℝ)*v i=(z:ℝ) ∧ |(z:ℝ)|≤Q*D
  distinct : ∀ a∈points,∀ b∈points,a≠b→1<dist a b
  gap : ∀ a∈points,∀ b∈points,∀ c∈points,∀ e∈points,a≠b→c≠e→s(a,b)≠s(c,e)→1< |dist a b-dist c e|

/-- One uniform denominator, centered before rounding. The finite index set is
arbitrary; there is no independence assumption on any of its edge lengths. -/
theorem round_index_cloud {d Q:ℕ} {I:Type*} [Fintype I] (i₀:I) (V:I→EuclideanSpace ℝ (Fin d))
    {g D σ ε:ℝ} (hQ:0<Q) (hσ:0<σ) (hε:sqrt d/(2*Q)≤ε) (hD:0≤D)
    (hd:∀ i j, i≠j→g<dist (V i) (V j) ∧ dist (V i) (V j)≤D)
    (hg:∀ i j u v, i≠j→u≠v→s(i,j)≠s(u,v)→g< |dist (V i) (V j)-dist (V u) (V v)|)
    (slack:1+4*ε≤σ*g) : Nonempty (GridCloud d (Fintype.card I) Q (σ*D+2*ε)) := by
  classical
  have εpos:0≤ε:= (show 0≤sqrt (d:ℝ)/(2*(Q:ℝ)) by positivity).trans hε
  let W:=fun i => σ • (V i - V i₀)
  let G:=fun i => gridRound Q (W i)
  have hp (i) : dist (G i) (W i)≤ε := (gridRound_dist hQ _).trans hε
  have sc (i j) : dist (W i) (W j)=σ*dist (V i) (V j) := by
    dsimp only [W]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hσ,dist_sub_right]
  have close (i j) : |dist (G i) (G j)-σ*dist (V i) (V j)|≤2*ε := by
    rw [←sc];exact perturb_pair_length (hp i) (hp j)
  have edge (i j:I) (h:i≠j):1<dist (G i) (G j) ∧ dist (G i) (G j)≤σ*D+2*ε := by
    have cl:=abs_le.mp (close i j)
    have e:=mul_lt_mul_of_pos_left (hd i j h).1 hσ
    have e':=mul_le_mul_of_nonneg_left (hd i j h).2 hσ.le
    constructor <;> linarith [cl.1,cl.2]
  have gj:Function.Injective G:=by
    intro i j eq
    by_contra h
    have bad:=(edge i j h).1
    rw [eq,dist_self] at bad
    linarith
  let A:=Finset.univ.image G
  have bound:0≤σ*D+2*ε:=by positivity
  have all (i j:I):dist (G i) (G j)≤σ*D+2*ε:=by
    by_cases h:i=j
    · simpa [h] using bound
    · exact (edge i j h).2
  have g0:G i₀=0:=by
    ext i
    norm_num [G,W,gridRound]
  refine ⟨⟨A,?_,?_,?_,?_,?_⟩⟩
  · exact (Finset.card_image_of_injective _ gj).trans card_univ
  · apply Metric.diam_le_of_forall_dist_le bound
    intro x hx y hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    exact all i j
  · intro x hx a
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨z,ze,_⟩:=gridRound_coordinate hQ (W i) a
    refine ⟨z,ze,?_⟩
    have absb : |(G i) a|≤σ*D+2*ε:=by
      have c:=PiLp.dist_apply_le (G i) (G i₀) a
      rw [g0,Real.dist_eq] at c
      simpa using c.trans (g0 ▸ all i i₀)
    change (Q:ℝ)*(G i) a=(z:ℝ) at ze
    rw [←ze,abs_mul,abs_of_nonneg (Nat.cast_nonneg Q)]
    exact mul_le_mul_of_nonneg_left absb (Nat.cast_nonneg _)
  · intro x hx y hy neq
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    exact (edge i j (fun h=>neq (congrArg G h))).1
  · intro x hx y hy u hu v hv xy uv diff
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    obtain ⟨k,_,rfl⟩:=mem_image.mp hu
    obtain ⟨l,_,rfl⟩:=mem_image.mp hv
    have m:=hg i j k l (fun h=>xy (congrArg G h)) (fun h=>uv (congrArg G h))
      (fun h=>diff (congrArg (Sym2.map G) h))
    apply perturb_length_gap (close i j) (close k l)
    rw [←mul_sub,abs_mul,abs_of_pos hσ]
    linarith [mul_lt_mul_of_pos_left m hσ]

theorem GridCloud.subset {d N n Q:ℕ} {D D':ℝ} (C:GridCloud d N Q D) (hl:n≤N) (hh:D≤D') :
    Nonempty (GridCloud d n Q D') := by
  have h:n≤C.points.card:=by simpa only [C.card] using hl
  obtain ⟨A,asub,ca⟩:=Finset.exists_subset_card_eq h
  have b:=Metric.diam_mono (s:=(A:Set (EuclideanSpace ℝ (Fin d)))) (t:=(C.points:Set _)) asub C.points.finite_toSet.isBounded
  refine ⟨⟨A,ca,b.trans (C.diam.trans hh),?_,?_,?_⟩⟩
  · intro v hv i
    obtain ⟨z,e,l⟩:=C.lattice v (asub hv) i
    exact ⟨z,e,l.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg Q))⟩
  · exact fun a ha b hb => C.distinct a (asub ha) b (asub hb)
  · exact fun a ha b hb c hc e he => C.gap a (asub ha) b (asub hb) c (asub hc) e (asub he)
end Erdos670.R5Clipped
