import R5IntegerCertificate
namespace Erdos670.R5Clipped
open Finset Real Set
noncomputable def fromNumerators {d:ℕ} (Q:ℕ) (x:Fin d→ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a => (x a:ℝ)/(Q:ℝ))

/-- Soundness in the reverse direction: a passing array really gives the
original n distinct Euclidean points, not a formal list of squared labels. -/
theorem BoundedIntegerWitness.grid_cloud {d n Q:ℕ} {D:ℝ}
    (Z:BoundedIntegerWitness d n Q D) (hQ:0<Q) (hD:0≤D) : Nonempty (GridCloud d n Q D) := by
  classical
  have qp:0<(Q:ℝ):=by exact_mod_cast hQ
  let V:=fun i=>fromNumerators Q (Z.coords i)
  have coord (i:Fin n) (a:Fin d):(Q:ℝ)*(V i) a=Z.coords i a:=by
    change (Q:ℝ)*((Z.coords i a:ℝ)/Q)=Z.coords i a
    field_simp
  have rt (i j):sqrt (integerSquare (Z.coords i) (Z.coords j))=(Q:ℝ)*dist (V i) (V j):=integerSquare_root (coord i) (coord j)
  have upper (i j):dist (V i) (V j)≤D:=by
    have u:=Z.upper i j
    rw [integerSquare_eq (coord i) (coord j),←mul_pow] at u
    exact (mul_le_mul_iff_right₀ qp).mp (le_of_sq_le_sq u (mul_nonneg qp.le hD))
  have low (i j) (h:i≠j):1<dist (V i) (V j):=by
    have l:(Q:ℝ)^2<(integerSquare (Z.coords i) (Z.coords j):ℝ):=by exact_mod_cast Z.lower i j h
    have r:=Real.lt_sqrt qp.le |>.mpr l
    rw [rt] at r
    linarith [(mul_lt_mul_iff_right₀ qp).mp (show (Q:ℝ)*1<(Q:ℝ)*dist (V i) (V j) by simpa using r)]
  have hj:Function.Injective V:=by
    intro i j he
    by_contra hn
    have h := low i j hn
    rw [he,dist_self] at h
    linarith
  let A:=Finset.univ.image V
  refine ⟨⟨A,?_,?_,?_,?_,?_⟩⟩
  · rw [show A.card=(Finset.univ:Finset (Fin n)).card from Finset.card_image_of_injective _ hj]
    simp
  · apply Metric.diam_le_of_forall_dist_le hD
    intro v hv w hw
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    obtain ⟨j,_,rfl⟩:=mem_image.mp hw
    exact upper i j
  · intro v hv a
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact ⟨Z.coords i a,coord i a,Z.height i a⟩
  · intro v hv w hw ne
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    obtain ⟨j,_,rfl⟩:=mem_image.mp hw
    exact low i j (fun h=>ne (congrArg V h))
  · intro a ha b hb c hc e he ab ce diff
    obtain ⟨i,_,rfl⟩:=mem_image.mp ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp hb
    obtain ⟨u,_,rfl⟩:=mem_image.mp hc
    obtain ⟨v,_,rfl⟩:=mem_image.mp he
    have g:=Z.compare i j u v (fun h=>ab (congrArg V h)) (fun h=>ce (congrArg V h))
      (fun h=>diff (congrArg (Sym2.map V) h))
    have s:=radical_gap_iff_int.mpr g
    rw [rt,rt,←mul_sub,abs_mul,abs_of_pos qp] at s
    exact (mul_lt_mul_iff_right₀ qp).mp (by simpa using s)

theorem exact_integer_grid_iff {d n Q:ℕ} {D:ℝ} (hQ:0<Q) (hD:0≤D) :
    Nonempty (GridCloud d n Q D) ↔ Nonempty (BoundedIntegerWitness d n Q D) :=
  ⟨fun ⟨C⟩=>C.integer_witness hQ,fun ⟨Z⟩=>Z.grid_cloud hQ hD⟩
end Erdos670.R5Clipped
