module

public import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-2 的给定对象

原题面：若 $F(x)=\frac{2}{2+x^2}$ 是随机变量 $X$ 的分布函数，
则 $X$ 的取值范围是（ ）
(A) $(-\infty,\infty)$；(B) $(0,\infty)$；
(C) $(-\infty,0)$；(D) $(0,1)$。

独立核算与答案（含回忆版疑点）：原式 $\frac{2}{2+x^2}$ 在全实轴上
**不是**分布函数：当 $x\to+\infty$ 时它趋于 $0$ 而非 $1$，且在
$x>0$ 上严格递减（分布函数应单调不减）。回忆版显然漏掉了分段定义。
按题目意图，应解释为支撑在 $(-\infty,0]$ 上的分布函数
$$
F(x)=\begin{cases}\dfrac{2}{2+x^2},&x\le0,\\1,&x>0.\end{cases}
$$
该函数在 $x\le0$ 上由 $0$ 增至 $1$（$F(0)=1$、$F(-\infty)=0$），
在 $x>0$ 恒为 $1$，单调、右连续，确为某个概率测度的分布函数；
其对应随机变量取值于 $(-\infty,0]$，且 $P(X>0)=0$、$P(X<0)=1$。
因此 $X$ 的取值范围为 $(-\infty,0)$，正确选项为 (C)。

建模说明：`rawF12` 为原题面表达式，`F12` 为修正后的分段表达式。
命题同时断言原式不能是任何概率测度的分布函数，修正后的 `F12`
是分布函数且支撑不含正半轴。
-/

/-- 原题面给出的表达式 $2/(2+x^2)$。 -/
noncomputable def rawF12 (x : ℝ) : ℝ := 2 / (2 + x ^ 2)

/-- 修正后的分布函数：在 $x\le0$ 取 $2/(2+x^2)$，在 $x>0$ 取 $1$。 -/
noncomputable def F12 (x : ℝ) : ℝ :=
  if x ≤ 0 then rawF12 x else 1

end

end awesome_exams.ma212.midterm.y2023_fall.p1_2
