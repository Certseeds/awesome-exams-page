module

public import awesome_exams.ma102a.final.y2024_spring.p4.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p4

open MeasureTheory Filter Set
open scoped Topology Interval

public section

/-- 势函数 $V(x,y)=\dfrac{x^3}{3}\ln y$，其微分为
$dV=x^2\ln y\,dx+\dfrac{x^3}{3y}\,dy$。 -/
private noncomputable def potential (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 3 / 3 * Real.log p.2

private lemma hasDerivAt_potential_comp
    {γ γ' : ℝ → ℝ × ℝ} {t : ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt γ (γ' s) s) (hy : 0 < (γ t).2) :
    HasDerivAt (fun s : ℝ => potential (γ s))
      (P (γ t).1 (γ t).2 * (γ' t).1 + Q (γ t).1 (γ t).2 * (γ' t).2) t := by
  have hx : HasDerivAt (fun s : ℝ => (γ s).1) (γ' t).1 t := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hderiv t)
    simpa [Function.comp_def] using h
  have hy' : HasDerivAt (fun s : ℝ => (γ s).2) (γ' t).2 t := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hderiv t)
    simpa [Function.comp_def] using h
  have hx3 : HasDerivAt (fun s : ℝ => (γ s).1 ^ 3)
      (3 * (γ t).1 ^ 2 * (γ' t).1) t := by
    have h := hx.pow 3
    convert h using 1
  have hlog : HasDerivAt (fun s : ℝ => Real.log ((γ s).2))
      ((γ' t).2 / (γ t).2) t := by
    have h := (Real.hasDerivAt_log hy.ne').comp t hy'
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h
  have hmul := (hx3.const_mul (1 / 3)).mul hlog
  have hfun : (fun s : ℝ => potential (γ s)) =
      fun s : ℝ => (1 / 3) * (γ s).1 ^ 3 * Real.log ((γ s).2) := by
    ext s
    simp only [potential]
    ring
  rw [hfun]
  convert hmul using 1
  unfold P Q
  field_simp [hy.ne']

/-- 第 4 题：沿曲线 $\sqrt{x^3}+\sqrt{y^3}=9$ 从 $(1,4)$ 到 $(4,1)$ 的
第二型曲线积分等于 $-\dfrac{2}{3}\ln 2$。 -/
theorem p4 : p4_stmt := by
  intro γ γ' a b hab hderiv hγ' ha hb hy hcurve
  let integrand : ℝ → ℝ := fun t =>
    P (γ t).1 (γ t).2 * (γ' t).1 + Q (γ t).1 (γ t).2 * (γ' t).2
  have hγcont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hderiv t).continuousAt
  have hcoord1 : Continuous (fun t : ℝ => (γ t).1) :=
    continuous_fst.comp hγcont
  have hcoord2 : Continuous (fun t : ℝ => (γ t).2) :=
    continuous_snd.comp hγcont
  have hlogcont : ContinuousOn (fun t : ℝ => Real.log ((γ t).2)) (uIcc a b) := by
    refine ContinuousOn.log (hcoord2.continuousOn) ?_
    intro t ht
    exact (hy t ht).ne'
  have hPcont : ContinuousOn (fun t : ℝ => P (γ t).1 (γ t).2) (uIcc a b) := by
    unfold P
    exact ((hcoord1.continuousOn.pow 2).mul hlogcont)
  have hQcont : ContinuousOn (fun t : ℝ => Q (γ t).1 (γ t).2) (uIcc a b) := by
    unfold Q
    refine (hcoord1.continuousOn.pow 3).div ?_ ?_
    · exact continuousOn_const.mul hcoord2.continuousOn
    · intro t ht
      have hpos := hy t ht
      positivity
  have hd1 : ContinuousOn (fun t : ℝ => (γ' t).1) (uIcc a b) :=
    continuous_fst.comp hγ' |>.continuousOn
  have hd2 : ContinuousOn (fun t : ℝ => (γ' t).2) (uIcc a b) :=
    continuous_snd.comp hγ' |>.continuousOn
  have hintcont : ContinuousOn integrand (uIcc a b) :=
    (hPcont.mul hd1).add (hQcont.mul hd2)
  have hderiv_all : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ => potential (γ s))
      (integrand t) t := by
    intro t ht
    exact hasDerivAt_potential_comp hderiv (hy t ht)
  have hval : ∫ t in a..b, integrand t = potential (γ b) - potential (γ a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all hintcont.intervalIntegrable
  have hline : lineIntegral γ γ' a b = ∫ t in a..b, integrand t := rfl
  rw [hline, hval, hb, ha]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have hVb : potential (4, 1) = 0 := by
    simp [potential]
  have hVa : potential (1, 4) = (2 / 3) * Real.log 2 := by
    simp only [potential, one_pow]
    rw [hlog4]
    ring_nf
  rw [hVb, hVa]
  ring_nf

end

end awesome_exams.ma102a.final.y2024_spring.p4
