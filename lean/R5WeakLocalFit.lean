import R5LocalErrorAlgebra
namespace Erdos670.R5Clipped
open Set Real

theorem scaled_weak_normal {α k M m T x y r : ℝ} (B:ScaleBudget α k M m T)
    (hx:0≤x) (hy:0≤y) (hxu:x≤m/k) (hyu:y≤m/k) (hxy:k^2*(y-x)=m*r) :
    |k^2*(normalY cP cLam y-normalY cP cLam x)-(-cLam*cP)*(m*r)|≤2000000*m^2 ∧
    |k^2*(normalZ cR cP cC ch cLam y-normalZ cR cP cC ch cLam x)-cSlope*(m*r)|≤2000000*m^2 := by
  have H (u:ℝ) (hn:0≤u) (hu:u≤m/k) :
      |k^2*(normalY cP cLam u-(-cLam*cP*u))|≤1000000*m^2 ∧
      |k^2*(normalZ cR cP cC ch cLam u-cC-cSlope*u)|≤1000000*m^2 := by
    obtain ⟨_,hj,hz⟩:=weak_normal_jet hn (hu.trans (B.eta_tiny.trans (by norm_num)))
    have hxk := (le_div_iff₀ B.pos.1).mp hu
    have p := pow_le_pow_left₀ (mul_nonneg hn B.pos.1.le) hxk 2
    rw [mul_pow] at p
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k)]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg k),p,sq_nonneg m]
    · nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg k),p]
  obtain ⟨xY,xZ⟩:=H x hx hxu
  obtain ⟨yY,yZ⟩:=H y hy hyu
  have C (p q:ℝ) (hp:|p|≤1000000*m^2) (hq:|q|≤1000000*m^2) : |p-q|≤2000000*m^2 := by linarith [abs_sub p q]
  constructor
  · convert! C _ _ yY xY using 1
    rw [←hxy]; ring_nf
  · convert! C _ _ yZ xZ using 1
    rw [←hxy]; ring_nf

theorem weak_native_fit {α k M m T t u d x y r:ℝ} (B:ScaleBudget α k M m T)
    (hd:T≤d) (hdu:d/M∈Icc (0:ℝ) (1/2)) (ht:u-t=d/M)
    (hx:0≤x) (hy:0≤y) (hxu:x≤m/k) (hyu:y≤m/k)
    (hr:0≤r) (hxy:k^2*(y-x)=m*r) (hspace:r*T≤d)
    (hreg:m^2*|r^2/d-(k/M)^2*d|≤45/α^3) :
    |dist (k^2 • weak5 cR cP cC ch cLam (cΘ u) y) (k^2 • weak5 cR cP cC ch cLam (cΘ t) x)-
        k^2*localProfile (m/k) (d/M)|≤1/10^6 := by
  let p := dist (k^2 • weak5 cR cP cC ch cLam (cΘ u) y) (k^2 • weak5 cR cP cC ch cLam (cΘ t) x)
  let L := k^2*localChord (d/M)
  let q := k^2*localProfile (m/k) (d/M)
  let Y := k^2*(normalY cP cLam y-normalY cP cLam x)
  let Z := k^2*(normalZ cR cP cC ch cLam y-normalZ cR cP cC ch cLam x)
  let Y' := (-cLam*cP)*(m*r)
  let Z' := cSlope*(m*r)
  have hdp := B.pos.2.2.2.trans_le hd
  have hmk := B.pos.2.2.1
  have hkp := B.pos.1
  have hMP := B.pos.2.1
  have he : 0≤m/k := div_nonneg hmk.le hkp.le
  have hL : d≤L := by
    have hC := (local_profile_band he (B.eta_tiny.trans (by norm_num)) hdu).1
    have hm := mul_le_mul_of_nonneg_right B.hmk (div_nonneg hdp.le hMP.le)
    rw [show M*(d/M)=d by field_simp] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hC (sq_nonneg k))
  have hq : d≤q := hL.trans (mul_le_mul_of_nonneg_left (local_profile_band he (B.eta_tiny.trans (by norm_num)) hdu).2.1 (sq_nonneg _))
  have hp2 : p^2=L^2+Y^2+Z^2 := by
    unfold p L Y Z localChord
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k),mul_pow,weak_local_sq,
      show cΘ u-cΘ t=cω*(d/M) by unfold cΘ;rw [←ht];ring]
    ring
  have hq2 : q^2=L^2+cVel^2*m^2*(k/M)^2*d^2 := by
    unfold q L localProfile
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp [hkp.ne',hMP.ne']
  have hv2 : cVel^2=cSlope^2+(cLam*cP)^2 := sq_sqrt (by positivity)
  have hn : Y'^2+Z'^2=cVel^2*m^2*r^2 := by unfold Y' Z';rw [hv2];ring
  obtain ⟨yerr,zerr⟩ := scaled_weak_normal B hx hy hxu hyu hxy
  have hmr : 0≤m*r := mul_nonneg hmk.le hr
  have yl : |Y'|≤100*(m*r) := by
    unfold Y'
    rw [abs_mul,abs_of_nonneg hmr]
    exact mul_le_mul_of_nonneg_right (by norm_num [cLam,cγ,ch,cP]) hmr
  have zl : |Z'|≤100*(m*r) := by
    unfold Z'
    rw [abs_mul,abs_of_nonneg hmr,abs_of_pos velocity_bounds.1]
    exact mul_le_mul_of_nonneg_right velocity_bounds.2.1.le hmr
  have hye := square_error (x:=Y) (y:=Y') yerr yl
  have hze := square_error (x:=Z) (y:=Z') zerr zl
  have rg := mul_le_mul_of_nonneg_right hreg hdp.le
  have vel := pow_le_pow_left₀ velocity_bounds.2.2.1.le velocity_bounds.2.2.2.le 2
  have rr0 : 0≤(45/α^3)*d := by linarith [mul_nonneg (mul_nonneg (sq_nonneg m) (abs_nonneg (r^2/d-(k/M)^2*d))) hdp.le]
  have vreg := mul_le_mul vel rg (mul_nonneg (mul_nonneg (sq_nonneg m) (abs_nonneg _)) hdp.le) (by norm_num)
  have ex : cVel^2*m^2*(r^2-(k/M)^2*d^2)=(cVel^2)*((m^2*(r^2/d-(k/M)^2*d))*d) := by field_simp [hdp.ne']
  have vh : |cVel^2*m^2*(r^2-(k/M)^2*d^2)|≤10000*(45/α^3)*d := by
    rw [ex,abs_mul,abs_of_nonneg (sq_nonneg cVel),abs_mul,abs_of_pos hdp,abs_mul,abs_of_nonneg (sq_nonneg m)]
    linarith
  have se := abs_add_le (Y^2-Y'^2) (Z^2-Z'^2)
  have ee := abs_add_le ((Y^2-Y'^2)+(Z^2-Z'^2)) (cVel^2*m^2*(r^2-(k/M)^2*d^2))
  have E : p^2-q^2=((Y^2-Y'^2)+(Z^2-Z'^2))+cVel^2*m^2*(r^2-(k/M)^2*d^2) := by
    rw [hp2,hq2];linear_combination hn
  apply length_error_of_square (p:=p) (q:=q) dist_nonneg hdp hq
  rw [E]
  have pay := weak_square_budget B hd hspace
  nlinarith only [ee,se,hye,hze,vh,pay,mul_nonneg (pow_nonneg hmk.le 3) hr,pow_nonneg hmk.le 4]

end Erdos670.R5Clipped
