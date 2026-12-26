module

public import awesome_exams.ma212.midterm.y2022_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-3

原题面：从四个选项中选择离散随机变量分布函数（c.d.f.）的图；
选项 (D) 为
$$F_X(x)=\begin{cases}
x,&0\le x<0.5,\\
0.5,&0.5\le x<1,\\
x-0.5,&1\le x<1.5,\\
1,&x\ge1.5.
\end{cases}$$

独立核算与答案：(A) 不单调、(B) 取值超过 $1$、(C) 为密度性质，
均非合法分布函数；(D) 单调不减、连续、$F(-\infty)=0$、
$F(+\infty)=1$，且等于 $[0,0.5]\cup[1,1.5]$ 上均匀测度的分布函数，
故正确选项为 (D)。

注：题面写“discrete random variable”，但 (D) 实际为连续型分布函数
（无跳点）；只有 (D) 满足分布函数条件，本命题据此建模。
-/

/-- 选择题 1-3（选项 (D)）：`cdf13` 是合法分布函数，且是
测度 `measure13` 的分布函数。 -/
abbrev p1_3_stmt : Prop :=
  IsProbabilityMeasure measure13 ∧
  (∀ x : ℝ, measure13.real (Set.Iic x) = cdf13 x) ∧
  IsCDF13 cdf13

end

end awesome_exams.ma212.midterm.y2022_fall.p1_3
