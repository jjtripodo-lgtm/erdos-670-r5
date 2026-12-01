import R5CloudTransfer
namespace Erdos670.R5Clipped
open Finset Real Set Filter
/-- Original FC #670 hypothesis alone forces individual distances ≥1 on
every set with a third point. It says nothing of this kind for two points. -/
theorem individual_of_unordered {X:Type*} [PseudoMetricSpace X] (A:Finset X) (hA:2<A.card)
    (g:∀ a∈A,∀ b∈A,∀ c∈A,∀ e∈A,a≠b→c≠e→s(a,b)≠s(c,e)→1≤|dist a b-dist c e|)
    {x y:X} (hx:x∈A) (hy:y∈A) (hxy:x≠y) : 1≤dist x y := by
  classical
  have c:({x,y}:Finset X).card<A.card:=by simpa [hxy] using hA
  obtain ⟨z,hz,hn⟩:=Finset.exists_mem_notMem_of_card_lt_card c
  have zx:z≠x:=fun e=>hn (by simp [e])
  have zy:z≠y:=fun e=>hn (by simp [e])
  have dd:s(x,z)≠s(y,z):=fun e=>by
    rcases Sym2.eq_iff.mp e with h|h
    · exact hxy h.1
    · exact zx h.1.symm
  exact (g x hx z hz y hy z hz zx.symm zy.symm dd).trans (abs_dist_sub_le x y z)

/-- General nonlinear-free quantization interface: any genuine FC metric set
of ≥3 points pays the radius using one common scaling, and produces a bounded
coordinate grid with unchanged exact cardinality and strict unordered gaps. -/
theorem any_fixed_grid_of_actual {d Q:ℕ} (A:Finset (EuclideanSpace ℝ (Fin d)))
    (size:2<A.card) (hQ:0<Q)
    (g:∀ a∈A,∀ b∈A,∀ c∈A,∀ e∈A,a≠b→c≠e→s(a,b)≠s(c,e)→1≤|dist a b-dist c e|)
    {σ ε:ℝ} (hε:sqrt d/(2*(Q:ℝ))≤ε) (slack:1+4*ε<σ) :
    Nonempty (GridCloud d A.card Q (σ*Metric.diam (A:Set (EuclideanSpace ℝ (Fin d)))+2*ε)) := by
  classical
  have ep:0≤ε:=(show 0≤sqrt (d:ℝ)/(2*(Q:ℝ)) by positivity).trans hε
  have sp:0<σ:=by linarith
  let t:ℝ:=((1+4*ε)/σ+1)/2
  have hrat:(1+4*ε)/σ<1:=(div_lt_one sp).mpr slack
  have lt1:t<1:=by dsimp [t];linarith
  have pay:1+4*ε≤σ*t:=by dsimp [t];field_simp;linarith
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (show 0<A.card by omega)
  let V:↥A→EuclideanSpace ℝ (Fin d):=Subtype.val
  have hj:Function.Injective V:=Subtype.val_injective
  have hsize:Fintype.card ↥A=A.card:=Fintype.card_coe A
  rw [←hsize]
  apply round_index_cloud (g:=t) (i₀:=(⟨i,hi⟩:↥A)) V hQ sp hε Metric.diam_nonneg _ _ pay
  · intro i j neq
    exact ⟨lt1.trans_le (individual_of_unordered A size g i.property j.property (hj.ne neq)),
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property⟩
  · intro i j u v hij huv hp
    exact lt1.trans_le (g _ i.property _ j.property _ u.property _ v.property (hj.ne hij) (hj.ne huv)
      (fun e=>hp (Sym2.map.injective hj e)))

/-- Explicit finite version: NO eventual-n threshold or unknown constant is
hidden. One can take any integer Q > 16 sqrt d (c+1)/(C-c). -/
theorem finite_lattice_transfer {d n Q:ℕ} {c C:ℝ} (cp:0≤c) (cc:c<C) (hn:3≤n)
    (window:4*sqrt d/((C-c)/(4*(c+1)))<(Q:ℝ))
    (A:Finset (EuclideanSpace ℝ (Fin d))) (size:A.card=n)
    (lim:Metric.diam (A:Set (EuclideanSpace ℝ (Fin d)))≤c*(n:ℝ)^2)
    (gap:∀ a∈A,∀ b∈A,∀ u∈A,∀ v∈A,a≠b→u≠v→s(a,b)≠s(u,v)→1≤|dist a b-dist u v|) :
    Nonempty (GridCloud d n Q (C*(n:ℝ)^2)) := by
  let t:ℝ:=(C-c)/(4*(c+1))
  have tp:0<t:=div_pos (sub_pos.mpr cc) (by positivity)
  have eq:t*(4*(c+1))=C-c:=by unfold t;field_simp
  let σ:ℝ:=1+2*t
  have hQ : 4*sqrt d/t<(Q:ℝ):=by
    change 4*sqrt d/((C-c)/(4*(c+1)))<(Q:ℝ)
    exact window
  have q':0<(Q:ℝ):=((by positivity):0≤4*sqrt (d:ℝ)/t).trans_lt hQ
  have hq:0<Q:=by exact_mod_cast q'
  let ε:ℝ:=sqrt d/(2*(Q:ℝ))
  have eb:ε<t/8:=by
    have h := (div_lt_iff₀ tp).mp hQ
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

  have src:=any_fixed_grid_of_actual A (by omega) hq gap (σ:=σ) (ε:=ε) le_rfl (by dsimp [σ];linarith)
  obtain ⟨S⟩:=src
  have sz:(1:ℝ)≤(n:ℝ)^2:=by exact_mod_cast (show 1≤n^2 by nlinarith)
  apply S.subset (le_of_eq size.symm)
  have m:=mul_le_mul_of_nonneg_left lim (show 0≤σ by dsimp [σ];positivity)
  dsimp only [σ] at m
  nlinarith only [m,eb,eq,mul_nonneg tp.le (sub_nonneg.mpr sz),
    mul_nonneg (mul_nonneg tp.le cp) (sq_nonneg (n:ℝ)),
    congrArg (fun x:ℝ=>x*(n:ℝ)^2) eq,tp,sz]

/-- For a fixed dimension and any positive cap slack one denominator works for
ALL sufficiently large n and ALL genuine configurations in that dimension.
No input coordinate height or positive margin on the given comparison is imposed. -/
theorem uniform_lattice_transfer {d:ℕ} {c C:ℝ} (cp:0≤c) (cc:c<C) :
    ∃ Q:ℕ, 0<Q ∧ ∀ᶠ n:ℕ in atTop, ∀ A:Finset (EuclideanSpace ℝ (Fin d)), A.card=n →
      Metric.diam (A:Set (EuclideanSpace ℝ (Fin d)))≤c*(n:ℝ)^2 →
      (∀ a∈A,∀ b∈A,∀ u∈A,∀ v∈A,a≠b→u≠v→s(a,b)≠s(u,v)→1≤|dist a b-dist u v|) →
      Nonempty (GridCloud d n Q (C*(n:ℝ)^2)) := by
  let t:ℝ:=(C-c)/(4*(c+1))
  have tp:0<t:=div_pos (sub_pos.mpr cc) (by positivity)
  obtain ⟨Q,hQ⟩:=exists_nat_gt (4*sqrt d/t)
  have q':0<(Q:ℝ):=((by positivity):0≤4*sqrt (d:ℝ)/t).trans_lt hQ
  refine ⟨Q,by exact_mod_cast q',?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  exact finite_lattice_transfer cp cc hn hQ
end Erdos670.R5Clipped
