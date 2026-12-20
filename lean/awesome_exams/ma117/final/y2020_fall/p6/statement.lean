module

public import awesome_exams.ma117.final.y2020_fall.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2020 秋 期末 第 6 题（计算/作图题）

原题面：
- 6-1：对 $y=\frac{x^2+1}{x+1}$，找出所有可能存在的局部极值点与绝对极值点的坐标，
  以及拐点；
- 6-2：画出上述函数的图形（标出所有渐近线与一些特殊点，如局部极大、极小点，
  拐点，截距）。

形式化口径：
- 6-1 形式化为 `p6_1_stmt`：精确给出
  - 局部极大点 $(-1-\sqrt2,\,-2-2\sqrt2)$ 与局部极小点
    $(-1+\sqrt2,\,-2+2\sqrt2)$，并断言它们是定义域内全部局部极值点；
  - 在定义域 $\mathbb{R}\setminus\{-1\}$ 上不存在绝对最大值与绝对最小值
    （$x\to-\infty$ 与 $x\to-1^-$ 时 $y\to-\infty$；
    $x\to+\infty$ 与 $x\to-1^+$ 时 $y\to+\infty$）；
  - 在定义域内无拐点（$y''=\frac4{(x+1)^3}$ 在定义域内恒不为零）。
- 6-2 中要求标出的全部渐近线与截距形式化为 `p6_2_stmt`：
  - 竖直渐近线 $x=-1$：$\lim_{x\to-1^-}f_6(x)=-\infty$ 且
    $\lim_{x\to-1^+}f_6(x)=+\infty$；
  - 斜渐近线 $y=x-1$：$\lim_{x\to+\infty}(f_6(x)-(x-1))=0$ 且
    $\lim_{x\to-\infty}(f_6(x)-(x-1))=0$；
  - $y$ 轴截距 $f_6(0)=1$，且在定义域 $\mathbb{R}\setminus\{-1\}$ 内无 $x$ 轴截距。
- 总命题 `p6_stmt` 为 `p6_1_stmt ∧ p6_2_stmt`。 -/

/-- 第 6-1 题：$y=(x^2+1)/(x+1)$ 的全部局部极值点、无绝对极值、无拐点。 -/
abbrev p6_1_stmt : Prop :=
  f6 (-1 - Real.sqrt 2) = -2 - 2 * Real.sqrt 2 ∧
  f6 (-1 + Real.sqrt 2) = -2 + 2 * Real.sqrt 2 ∧
  IsLocalMax f6 (-1 - Real.sqrt 2) ∧
  IsLocalMin f6 (-1 + Real.sqrt 2) ∧
  (∀ x : ℝ, x ≠ -1 → IsLocalMax f6 x → x = -1 - Real.sqrt 2) ∧
  (∀ x : ℝ, x ≠ -1 → IsLocalMin f6 x → x = -1 + Real.sqrt 2) ∧
  (¬ ∃ x : ℝ, x ≠ -1 ∧ ∀ y : ℝ, y ≠ -1 → f6 x ≤ f6 y) ∧
  (¬ ∃ x : ℝ, x ≠ -1 ∧ ∀ y : ℝ, y ≠ -1 → f6 y ≤ f6 x) ∧
  (∀ x : ℝ, x ≠ -1 → ¬ IsInflectionPoint f6 x)

/-- 第 6-2 题：竖直渐近线 $x=-1$、斜渐近线 $y=x-1$、$y$ 轴截距 $(0,1)$ 及无 $x$ 轴截距。 -/
abbrev p6_2_stmt : Prop :=
  Tendsto f6 (𝓝[<] (-1 : ℝ)) atBot ∧
  Tendsto f6 (𝓝[>] (-1 : ℝ)) atTop ∧
  Tendsto (fun x : ℝ => f6 x - (x - 1)) atTop (𝓝 0) ∧
  Tendsto (fun x : ℝ => f6 x - (x - 1)) atBot (𝓝 0) ∧
  f6 0 = 1 ∧
  (∀ x : ℝ, x ≠ -1 → f6 x ≠ 0)

/-- 第 6 题总命题：6-1 与 6-2 的合取。 -/
abbrev p6_stmt : Prop :=
  p6_1_stmt ∧ p6_2_stmt

end

end awesome_exams.ma117.final.y2020_fall.p6
