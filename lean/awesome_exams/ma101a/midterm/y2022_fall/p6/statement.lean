module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 6 题（证明题：极限存在性与方程根的存在性）

原题面：设实数 $a,b$ 满足 $a>0,\ \ln(1+a)<b<a$。令
$f(x)=b-x\ln\left(1+\frac{a}{x}\right)$。
6-1 证明：$\lim_{x\to+\infty}f(x)$ 存在且有限。
6-2 证明：存在实数 $t>1$，使得 $t\ln\left(1+\frac{a}{t}\right)=b$。

形式化约定：
- 实数 `a b : ℝ`；前提 `0 < a`、`Real.log (1 + a) < b`、`b < a` 三者缺一不可；
  其中 `Real.log` 为自然对数，$\ln(1+a)$ 即 `Real.log (1 + a)`；
- 函数 $f(x)=b-x\ln(1+a/x)$ 直接写成 `fun x : ℝ => b - x * Real.log (1 + a / x)`，
  未另设 `defs.lean`；
- “$x\to+\infty$” 用实数上的 `atTop` 滤子（`Tendsto g atTop (𝓝 L)` 即 $g(x)\to L$，$x\to+\infty$）；
- 6-1 “极限存在且有限” 写成 `∃ L : ℝ, Tendsto (fun x : ℝ => b - x * Real.log (1 + a / x)) atTop (𝓝 L)`；
  事实上极限值为 $b-a$（由 $\lim_{x\to+\infty}x\ln(1+a/x)=a$ 得），
  但题面只要求极限存在且有限，故采用存在量词形式，`L` 为实数即“有限”；
- 6-2 “存在实数 $t>1$” 写成 `∃ t : ℝ, 1 < t ∧ ...`，是严格大于 $1$（不是 $0<t$）；
  结论等式方向为 `t * Real.log (1 + a / t) = b`，它等价于 $f(t)=0$
  （因为 `f t = b - t * Real.log (1 + a / t)`）；
  当 $t>1$ 时 $1+a/t>0$，`Real.log` 有定义；
- 6-1 与 6-2 共享同一组前提 `0 < a`、`Real.log (1 + a) < b`、`b < a`；
  合并命题取二者合取 `p6_1_stmt ∧ p6_2_stmt`。
-/

/-- 第 6-1 题命题：当 $a>0$ 且 $\ln(1+a)<b<a$ 时，$f(x)=b-x\ln(1+a/x)$ 在
$x\to+\infty$ 时存在有限极限（事实上极限为 $b-a$）。 -/
abbrev p6_1_stmt : Prop :=
  ∀ (a b : ℝ), 0 < a → Real.log (1 + a) < b → b < a →
    ∃ L : ℝ, Tendsto (fun x : ℝ => b - x * Real.log (1 + a / x)) atTop (𝓝 L)

/-- 第 6-2 题命题：当 $a>0$ 且 $\ln(1+a)<b<a$ 时，存在实数 $t>1$ 使
$t\ln(1+a/t)=b$（即 $f(t)=0$）。 -/
abbrev p6_2_stmt : Prop :=
  ∀ (a b : ℝ), 0 < a → Real.log (1 + a) < b → b < a →
    ∃ t : ℝ, 1 < t ∧ t * Real.log (1 + a / t) = b

/-- 第 6 题（整道大题，含 6-1 与 6-2 两小问）：`p6_1_stmt ∧ p6_2_stmt`。 -/
abbrev p6_stmt : Prop := p6_1_stmt ∧ p6_2_stmt

end

end awesome_exams.ma101a.midterm.y2022_fall.p6
