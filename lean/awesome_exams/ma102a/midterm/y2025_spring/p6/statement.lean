module

public import awesome_exams.ma102a.midterm.y2025_spring.p6.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.EReal.Inv

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p6

@[expose] public section

/-!
# MA102a 2025 春 期中 第六大题：命题陈述

原题面指数为正指数 $+\frac{1}{x^2+y^2}$（若改为负指数结论才会变成可微；
此处严格忠实题面正指数）。结论是 $f$ 在 $(0,0)$ 处不可微。

证明路线提示（供 Prover 参考）：
1. 反设 `h : DifferentiableAt ℝ f (0, 0)`，由 `h.continuousAt` 得 `ContinuousAt f (0, 0)`，
   即 `Tendsto f (𝓝 (0, 0)) (𝓝 0)`（注意 `f (0, 0) = 0`）。
2. 沿 $x$ 轴方向趋于原点，例如考虑映射 `g : ℝ → ℝ × ℝ := fun x => (x, 0)`，
   有 `Tendsto g (𝓝[≠] 0) (𝓝 (0, 0))`（或直接用点列 `x_n = (n : ℝ)⁻¹` 配合 `nhds` 收敛），
   且在 `x ≠ 0` 时 `f (x, 0) = Real.exp (1 / x ^ 2)`。
3. 当 `x → 0`（且 `x ≠ 0`）时 `1 / x ^ 2 → atTop`（可用 `Filter.Tendsto.inv_tendsto_atTop`
   结合 `tendsto_pow_atTop` 或 `tendsto_inv_nhds_zero` 相关引理），
   从而 `Real.exp (1 / x ^ 2) → atTop`（`Real.tendsto_exp_atTop`）。
4. 连续要求在 `𝓝 (0, 0)` 上最终 `f p < 1`，而沿该路径最终 `f (g x) > 1`，
   交集非空导致矛盾（可用 `Filter.Tendsto` 的 `eventually` 相交或 `nhds` 内 `ε = 1` 球估计）。
-/

/-- 第六大题命题：$f$ 在 $(0,0)$ 处不可微（事实上沿 $x$ 轴发散，在原点不连续）。 -/
abbrev p6_stmt : Prop :=
  ¬ DifferentiableAt ℝ f (0, 0)

end

end awesome_exams.ma102a.midterm.y2025_spring.p6
