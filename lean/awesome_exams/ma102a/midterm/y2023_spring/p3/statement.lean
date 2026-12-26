module

public import awesome_exams.ma102a.midterm.y2023_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p3

open MeasureTheory

@[expose] public section

/-!
# MA102a 2023 春 期中 第三题

原题面：
设 $f(x)$ 是 $[a,b]$ 上可积的非负函数。
- 3-1：试证明 $\sqrt{f(x)}$ 在 $[a,b]$ 上可积。
- 3-2：若 $f(x)>0$，问 $\frac{1}{\sqrt{f(x)}}$ 在 $[a,b]$ 上是否必可积？
  若是，请证明；若否，请举例。

形式化约定：
- 题面为回忆版，3-2 原式分式括号不配对，按参考答案说明理解为 $\frac{1}{\sqrt{f(x)}}$，
  且 $f(x)>0$ 在 $[a,b]$ 上处处成立。
- 区间默认非退化：在 3-1 中附加 $a < b$ 作为区间前提（3-2 给出 $[0,1]$ 上的反例存在性）。
- 关于“可积”的编码：本题参考答案明确区分古典 Riemann 可积与反常积分收敛
  （答案原话：“虽然反常积分 $\int_0^1 x^{-1/2}dx=2$ 收敛，但本题问的是 Riemann 可积性，
  无界函数不属于 Riemann 可积函数类”）。若只用 Lebesgue 意义下的 `IntervalIntegrable`，
  $x^{-1/2}$ 在 $[0,1]$ 上 Lebesgue 可积，3-2 的反例将不成立。
  因此这里用 `RiemannIntegrableOn f a b`（定义为 `IntervalIntegrable f volume a b`
  且在 $[a,b]$ 上有界）编码 Riemann 可积：对 3-1 保持平方根封闭性可证，对 3-2 准确反映
  “$1/\sqrt{f}$ 在 $0$ 附近无界从而不可 Riemann 积”的结论。
- 3-2 取参考答案给出的反例 $[a,b]=[0,1]$，`counterexampleFun` 在 $x=0$ 处取 $1$、
  在 $0<x\le1$ 上取 $x$。命题陈述为反例存在性（对应“若否，请举例”）。
-/

/-- 3-1：若 $f$ 在 $[a,b]$ 上 Riemann 可积且在 $[a,b]$ 上非负，则 $\sqrt{f}$ 可积。 -/
abbrev p3_1_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b →
    RiemannIntegrableOn f a b →
    (∀ x ∈ Set.Icc a b, 0 ≤ f x) →
    RiemannIntegrableOn (fun x => Real.sqrt (f x)) a b

/-- 3-2：不一定可积。取 $[a,b]=[0,1]$ 与参考答案的反例函数 `counterexampleFun`，
它在 $[0,1]$ 上严格大于 $0$ 且 Riemann 可积，但 $1/\sqrt{f}$ 不可 Riemann 积。 -/
abbrev p3_2_stmt : Prop :=
  ∃ (f : ℝ → ℝ) (a b : ℝ), a < b ∧
    (∀ x ∈ Set.Icc a b, 0 < f x) ∧
    RiemannIntegrableOn f a b ∧
    ¬ RiemannIntegrableOn (fun x => 1 / Real.sqrt (f x)) a b

/-- 第 3 题：3-1 与 3-2 的合取。 -/
abbrev p3_stmt : Prop :=
  p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma102a.midterm.y2023_spring.p3
