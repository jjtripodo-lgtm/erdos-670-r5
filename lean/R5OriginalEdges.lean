import R5OccupiedProfiles
namespace Erdos670.R5Clipped.TrueRegister
open Set Real Finset
variable {M m T:ℕ} {k α:ℝ} (R:TrueRegister M m T k α)
noncomputable def leftT (i:Fin R.A.card):ℝ := (rankAt R.A i:ℝ)/(M:ℝ)
noncomputable def rightT (j:Fin R.B.card):ℝ := (rankAt R.B j:ℝ)/(M:ℝ)
noncomputable def xpos (i:Fin R.A.card):ℝ := (m:ℝ)*i.val/k^2
noncomputable def startW (j:Fin R.B.card):ℝ := (R.Z j:ℝ)/k^2
noncomputable def V5 := physical5 (k^2) cR cP cC ch cLam
  (fun i:Fin R.A.card=>cΘ (R.leftT i)) R.xpos
  (fun j:Fin R.B.card=>cΘ (R.rightT j)) (fun j=>rowHeight ((m:ℝ)/k) (R.rightT j) (R.startW j))
def paid (i j:R.V) : Prop :=
  Sum.elim (· ∈locDomain M T) (· ∈mixDomain k m) (R.code i j) ∧
  |dist (R.V5 i) (R.V5 j)-Sum.elim (localValue k M m) (crossValue k m) (R.code i j)|≤1/10^6

theorem paid_comm (i j:R.V) : R.paid i j ↔ R.paid j i := by
  have e:R.code i j=R.code j i:=congrArg R.ekey Sym2.eq_swap
  unfold paid;rw [e,dist_comm]
variable (B:ScaleBudget α k M m T)
include B

theorem left_range (i:Fin R.A.card) : R.leftT i∈Set.Ico (0:ℝ) (1/2) := by
  have h:=R.left _ (rankAt_mem R.A i.isLt)
  exact ⟨div_nonneg (Nat.cast_nonneg _) B.pos.2.1.le,h.2⟩
theorem right_range (j:Fin R.B.card) : R.rightT j∈Set.Ico (1/2:ℝ) 1 := by
  have h:=R.right _ (rankAt_mem R.B j.isLt)
  exact ⟨h.2,(div_lt_one B.pos.2.1).mpr (by exact_mod_cast h.1)⟩
theorem xpos_range (i:Fin R.A.card) : 0≤R.xpos i ∧ R.xpos i≤(m:ℝ)/k := by
  have hA: (i.val:ℝ)<(R.A.card:ℝ):=by exact_mod_cast i.isLt
  have hle: (i.val:ℝ)≤k := by linarith [R.width,B.pos.1]
  unfold xpos
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _),?_⟩
  rw [div_le_div_iff₀ (sq_pos_of_pos B.pos.1) B.pos.1]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)) B.pos.1.le]

theorem paid_weak {i j:Fin R.A.card} (hij:i<j) : R.paid (.inl j) (.inl i) := by
  let d:=rankAt R.A j-rankAt R.A i
  have lr:=rankAt_lt R.A hij j.isLt
  have hc : R.code (.inl j) (.inl i)=.inl (d:ℤ) := by
    change Sum.inl (diffKey (rankAt R.A j) (rankAt R.A i):ℤ)=_
    rw [diffKey_symm,diffKey_of_le lr.le]
  have sp := R.space _ (mem_union_left _ (rankAt_mem R.A i.isLt)) _ (mem_union_left _ (rankAt_mem R.A j.isLt)) lr
  have sd : (T:ℝ)<(d:ℝ) := by exact_mod_cast sp
  have e : R.leftT j-R.leftT i=(d:ℝ)/(M:ℝ) := by unfold d leftT;rw [Nat.cast_sub lr.le,sub_div]
  have rj:=R.left_range B j
  have ri:=R.left_range B i
  have hb:(d:ℝ)/(M:ℝ)∈Set.Icc 0 (1/2) := ⟨div_nonneg (Nat.cast_nonneg _) B.pos.2.1.le,by linarith [rj.2,ri.1]⟩
  have xpos : k^2*(R.xpos j-R.xpos i)=(m:ℝ)*((j.val-i.val:ℕ):ℝ) := by
    unfold xpos;rw [Nat.cast_sub (show i.val≤j.val from hij.le)];field_simp [B.pos.1.ne']
  have facts:=R.weakRank i j hij
  obtain ⟨li,ui⟩:=R.xpos_range B i
  obtain ⟨lj,uj⟩:=R.xpos_range B j
  have fit:=weak_native_fit B sd.le hb e li lj ui uj (Nat.cast_nonneg _) xpos facts.1 facts.2
  unfold paid
  rw [hc]
  simp only [Sum.elim_inl,Int.cast_natCast,localValue]
  exact ⟨⟨by simpa using sd,by simpa using hb⟩,fit⟩

theorem paid_strong {i j:Fin R.B.card} (hij:i<j) : R.paid (.inr j) (.inr i) := by
  let d:=rankAt R.B j-rankAt R.B i
  have lr:=rankAt_lt R.B hij j.isLt
  have hc : R.code (.inr j) (.inr i)=.inl (d:ℤ) := by
    change Sum.inl (diffKey (rankAt R.B j) (rankAt R.B i):ℤ)=_
    rw [diffKey_symm,diffKey_of_le lr.le]
  have sp := R.space _ (mem_union_right _ (rankAt_mem R.B i.isLt)) _ (mem_union_right _ (rankAt_mem R.B j.isLt)) lr
  have sd : (T:ℝ)<(d:ℝ) := by exact_mod_cast sp
  have e : R.rightT j-R.rightT i=(d:ℝ)/(M:ℝ) := by unfold d rightT;rw [Nat.cast_sub lr.le,sub_div]
  have rj:=R.right_range B j
  have ri:=R.right_range B i
  have hb:(d:ℝ)/(M:ℝ)∈Set.Icc 0 (1/2) := ⟨div_nonneg (Nat.cast_nonneg _) B.pos.2.1.le,by linarith [rj.2,ri.1]⟩
  have fit:=strong_native_fit B sd.le hb e ⟨ri.1,ri.2.le⟩ ⟨rj.1,rj.2.le⟩ (R.round i) (R.round j)
  unfold paid
  rw [hc]
  simp only [Sum.elim_inl,Int.cast_natCast,localValue]
  exact ⟨⟨by simpa using sd,by simpa using hb⟩,fit⟩

theorem paid_mixed (i:Fin R.A.card) (j:Fin R.B.card) : R.paid (.inl i) (.inr j) := by
  let c:=R.Z j+(m:ℤ)*i.val
  have hc: R.code (.inl i) (.inr j)=.inr c:=rfl
  have ec: (c:ℝ)/k^2=R.startW j+R.xpos i := by unfold c startW xpos;push_cast;ring
  have ri:=R.xpos_range B i
  have rj:=R.right_range B j
  have rt:R.rightT j∈Set.Icc (1/2:ℝ) 1 := ⟨rj.1,rj.2.le⟩
  have ro:|R.startW j-trueWarp ((m:ℝ)/k) (R.rightT j)|≤(m:ℝ)/(2*k^2):=R.round j
  have hdom:c∈mixDomain k m := by
    refine ⟨R.rightT j,rt,?_⟩
    rw [ec,show R.startW j+R.xpos i-trueWarp ((m:ℝ)/k) (R.rightT j)=
      (R.startW j-trueWarp ((m:ℝ)/k) (R.rightT j))+R.xpos i by ring]
    have tri:=abs_add_le (R.startW j-trueWarp ((m:ℝ)/k) (R.rightT j)) (R.xpos i)
    rw [abs_of_nonneg ri.1] at tri
    linarith [B.normalized_round.2,ri.2]
  have fit:=physical_cross_fit (θ:=cΘ (R.leftT i)) B rt ro ri.1 ri.2
  unfold paid
  rw [hc]
  refine ⟨hdom,?_⟩
  simp only [Sum.elim_inr,crossValue,ec]
  exact fit

theorem every_actual_edge {i j:R.V} (hij:i≠j) : R.paid i j := by
  cases i with
  | inl i =>
    cases j with
    | inr j=>exact R.paid_mixed B i j
    | inl j=>
      rcases lt_or_gt_of_ne (show i≠j by rintro rfl;exact hij rfl) with h|h
      · exact (R.paid_comm _ _).mp (R.paid_weak B h)
      · exact R.paid_weak B h
  | inr i =>
    cases j with
    | inl j=>exact (R.paid_comm _ _).mp (R.paid_mixed B j i)
    | inr j=>
      rcases lt_or_gt_of_ne (show i≠j by rintro rfl;exact hij rfl) with h|h
      · exact (R.paid_comm _ _).mp (R.paid_strong B h)
      · exact R.paid_strong B h
end Erdos670.R5Clipped.TrueRegister
