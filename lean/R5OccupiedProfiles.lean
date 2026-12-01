import R5PhysicalCross
import R5WeakLocalFit
import R5StrongLocalFit
import R5RegisterKeys
namespace Erdos670.R5Clipped
open Set Real
noncomputable def localValue (k M m:ℝ) (d:ℤ) := k^2*localProfile (m/k) ((d:ℝ)/M)
noncomputable def crossValue (k m:ℝ) (c:ℤ) := k^2*crossProfile (m/k) ((c:ℝ)/k^2)
def locDomain (M T:ℝ) : Set ℤ := {d | T<(d:ℝ) ∧ (d:ℝ)/M∈Icc (0:ℝ) (1/2)}
def mixDomain (k m:ℝ) : Set ℤ := {c | ∃ t∈Icc (1/2:ℝ) 1, |(c:ℝ)/k^2-trueWarp (m/k) t|≤2*(m/k)}

theorem live_profile_separation {α k M m T:ℝ} (B:ScaleBudget α k M m T) :
    (∀ d∈locDomain M T, 1+1/10^6<localValue k M m d ∧ localValue k M m d+1/10^6≤83614/100000*k^2) ∧
    (∀ c∈mixDomain k m, 1+1/10^6<crossValue k m c ∧ crossValue k m c+1/10^6≤83614/100000*k^2) ∧
    (∀ a∈locDomain M T,∀ b∈locDomain M T,a<b → 1+2*(1/10^6)<localValue k M m b-localValue k M m a) ∧
    (∀ a∈mixDomain k m,∀ b∈mixDomain k m,a<b → 1+2*(1/10^6)<crossValue k m b-crossValue k m a) ∧
    (∀ a∈locDomain M T,∀ b∈mixDomain k m, 1+2*(1/10^6)<crossValue k m b-localValue k M m a) := by
  obtain ⟨hk,hM,hm,_⟩:=B.pos
  have h0 := div_nonneg hm.le hk.le
  have hη := B.eta_tiny.trans (by norm_num : (1/10^24:ℝ)≤1/10^14)
  have hscale:1000000≤k^2 := by nlinarith only [sq_nonneg (k-1),B.hk]
  have hT : (10:ℝ)^24≤T := by simpa using B.pt 0 (by decide)
  have L {d:ℤ} (hd:d∈locDomain M T) : (d:ℝ)≤localValue k M m d ∧ localValue k M m d <574699/1000000*k^2 := by
    obtain ⟨hl,hh⟩:=hd
    obtain ⟨hc,hp,_,hmax⟩:=local_profile_band h0 hη hh
    have paid := mul_le_mul_of_nonneg_right B.hmk hh.1
    rw [show M*((d:ℝ)/M)=d by field_simp] at paid
    exact ⟨paid.trans (mul_le_mul_of_nonneg_left (hc.trans hp) (sq_nonneg k)),by
      unfold localValue;linarith [mul_lt_mul_of_pos_left hmax (sq_pos_of_pos hk)]⟩
  have C {c:ℤ} (hc:c∈mixDomain k m) :
      574993/1000000*k^2<crossValue k m c ∧ crossValue k m c<836136/1000000*k^2 := by
    obtain ⟨t,ht,hh⟩:=hc
    obtain ⟨l,r⟩:=cross_profile_band h0 hη ht hh
    unfold crossValue
    constructor <;> linarith [mul_lt_mul_of_pos_left l (sq_pos_of_pos hk),mul_lt_mul_of_pos_left r (sq_pos_of_pos hk)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨l,r⟩:=L hd
    constructor <;> linarith [hd.1]
  · intro c hc
    obtain ⟨l,r⟩:=C hc
    constructor <;> linarith
  · intro a ha b hb hab
    have step : (1:ℝ)≤(b:ℝ)-(a:ℝ) := by exact_mod_cast (show (1:ℤ)≤b-a by omega)
    have hh:=local_profile_advance h0 hη ha.2 hb.2 (div_lt_div_of_pos_right (by exact_mod_cast hab) hM)
    have pay:=mul_le_mul_of_nonneg_left hh (sq_nonneg k)
    have d:=(div_le_div_iff_of_pos_right hM).mpr step
    have g : 1≤k^2*((b:ℝ)/M-(a:ℝ)/M) := by
      have hpos : 0≤(b:ℝ)/M-(a:ℝ)/M := sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hab.le) hM.le)
      have t:=mul_le_mul_of_nonneg_right B.hmk hpos
      rw [show M*((b:ℝ)/M-(a:ℝ)/M)=(b:ℝ)-a by field_simp] at t
      linarith
    unfold localValue
    linarith
  · intro a ha b hb hab
    obtain ⟨t,ht,ta⟩:=ha
    obtain ⟨u,hu,ub⟩:=hb
    have hh:=cross_profile_advance h0 hη ht hu (ta.trans (by linarith [B.eta_tiny])) (ub.trans (by linarith [B.eta_tiny]))
      (div_le_div_of_nonneg_right (by exact_mod_cast hab.le) (sq_nonneg k))
    have pay:=mul_le_mul_of_nonneg_left hh (sq_nonneg k)
    have step : (1:ℝ)≤(b:ℝ)-(a:ℝ) := by exact_mod_cast (show (1:ℤ)≤b-a by omega)
    rw [show k^2*(10019/10000*((b:ℝ)/k^2-(a:ℝ)/k^2))=10019/10000*((b:ℝ)-a) by field_simp] at pay
    unfold crossValue
    linarith
  · intro a ha b hb
    linarith [(L ha).2,(C hb).1]
end Erdos670.R5Clipped
