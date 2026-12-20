module

public import awesome_exams.ma117.final.y2018_fall.p10.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p10

@[expose] public section

/-!
# MA117 2018 秋 期末 第十题（函数作图分析）

原题面：
- (1) For $y=x(6-2x)^2$, identify the coordinates of any local and
  absolute extreme points and inflection points；
- (2) Sketch the graph of the function. (Please identify some specific points,
  such as local maximum and minimum points, inflection points, and intercepts.)

**10(2) 说明**：10(2) 的绘图草图本身没有严格的数学命题谓词，因此未单独设立
`p10_2_stmt`；本文件在 `p10_1_stmt` 刻画 10(1) 结论，并在 `p10_stmt` 中补充
10(2) 要求标出的坐标截距（$x$ 轴截距 $y(x)=0\iff x=0\lor x=3$ 与 $y$ 轴截距
$y(0)=0$）。

计算：

$y=x(6-2x)^2=4x(x-3)^2=4x^3-24x^2+36x$。
$$y'=12(x-1)(x-3)=12x^2-48x+36,\qquad
  y''=24(x-2)=24x-48.$$
- 驻点 $x=1,3$。$y'>0$ 当 $x<1$ 或 $x>3$，$y'<0$ 当 $1<x<3$。
  故 $x=1$ 为局部极大点，$y(1)=1\cdot(6-2)^2=16$；
  $x=3$ 为局部极小点，$y(3)=3\cdot(6-6)^2=0$。
- 当 $x\to+\infty$ 时 $y\to+\infty$；当 $x\to-\infty$ 时 $y\to-\infty$，
  故不存在全局（绝对）最大值点与最小值点。
- 拐点：$y''=24(x-2)$ 在 $x<2$ 时为负（向下凹），在 $x>2$ 时为正（向上凹），
  且在 $x=2$ 变号；$y(2)=2(6-4)^2=8$，故唯一拐点为 $(2,8)$。
- 截距：$y=0$ 当且仅当 $x=0$ 或 $x=3$，$y$ 轴截距为 $(0,0)$。

形式化约定：

- 函数 $y$ 定义在 `defs.lean` 中；
- “局部极大/极小点”分别用 Mathlib 的 `IsLocalMax y 1`、`IsLocalMin y 3`
  以及对应函数值表达，并用全称断言局部极值点唯一分别为 $x=1$ 与 $x=3$；
- “无绝对极值点”编码为
  `¬ (∃ x, ∀ t, y t ≤ y x)`（无绝对最大值点）与
  `¬ (∃ x, ∀ t, y x ≤ y t)`（无绝对最小值点）；
- “拐点 $(2,8)$”用二阶导数 `deriv (deriv y)` 在 $x=2$ 处为 $0$、
  在 $x<2$ 为负、在 $x>2$ 为正号变化，以及 $y(2)=8$ 编码；
- 坐标截距编码为 `(∀ x : ℝ, y x = 0 ↔ x = 0 ∨ x = 3) ∧ y 0 = 0`，
  并合取入 `p10_stmt`。
-/

/-- 10(1)：$y=x(6-2x)^2$ 的唯一局部极大点为 $(1,16)$，唯一局部极小点为
$(3,0)$，无绝对极值点，唯一拐点为 $(2,8)$（由二阶导数在 $x=2$ 两侧变号确定）。 -/
abbrev p10_1_stmt : Prop :=
  IsLocalMax y 1 ∧ y 1 = 16 ∧
  IsLocalMin y 3 ∧ y 3 = 0 ∧
  (∀ x : ℝ, IsLocalMax y x → x = 1) ∧
  (∀ x : ℝ, IsLocalMin y x → x = 3) ∧
  ¬ (∃ x : ℝ, ∀ t : ℝ, y t ≤ y x) ∧
  ¬ (∃ x : ℝ, ∀ t : ℝ, y x ≤ y t) ∧
  y 2 = 8 ∧
  deriv (deriv y) 2 = 0 ∧
  (∀ x : ℝ, x < 2 → deriv (deriv y) x < 0) ∧
  (∀ x : ℝ, 2 < x → 0 < deriv (deriv y) x)

/-- 第十题：合取 10(1) 的极值与拐点结论，以及 10(2) 要求标出的坐标截距。 -/
abbrev p10_stmt : Prop :=
  p10_1_stmt ∧
  (∀ x : ℝ, y x = 0 ↔ x = 0 ∨ x = 3) ∧
  y 0 = 0

end

end awesome_exams.ma117.final.y2018_fall.p10
