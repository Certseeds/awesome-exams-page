module

public import awesome_exams.ma101a.final.y2020_fall.p6.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p6

open Filter
open scoped Topology

public section

/-- 第 6 题：由 $f(x)=o(1)$（实际上是 $f(x)=O(x)$）与 $x\ln x\to0$
得到 $f(x)\ln x\to0$，从而 $x^{f(x)}=e^{f(x)\ln x}\to1$。 -/
theorem p6 : p6_stmt := by
  intro f hf0 hdiff
  have hderiv : HasDerivAt f (deriv f 0) 0 := hdiff.hasDerivAt
  have hslope := hderiv.tendsto_slope_zero_right
  have hdiv : Tendsto (fun t : ℝ => f t / t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    rw [div_eq_mul_inv]
    simp [hf0, mul_comm]
  have hlog : Tendsto (fun t : ℝ => Real.log t * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) (by norm_num)
    simpa using h
  have hprod := hdiv.mul hlog
  have hflog : Tendsto (fun x : ℝ => f x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hprod' : Tendsto (fun x : ℝ => f x / x * (Real.log x * x)) (𝓝[>] (0 : ℝ))
        (𝓝 0) := by simpa using hprod
    refine hprod'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    field_simp [hxne]
  have hexp : Tendsto (fun x : ℝ => Real.exp (f x * Real.log x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hflog
    simpa [Function.comp_def] using h
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hx, mul_comm]

end

end awesome_exams.ma101a.final.y2020_fall.p6
