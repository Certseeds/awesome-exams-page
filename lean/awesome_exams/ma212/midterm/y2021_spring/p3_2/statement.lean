module

public import awesome_exams.ma212.midterm.y2021_spring.p3_2.defs
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-2

原题面：设随机变量 $X$ 满足 $P\{X=1\}=P\{X=2\}=\frac12$。
在条件 $X=i$ 下，随机变量 $Y$ 服从均匀分布 $U(0,i)$（$i=1,2$）。
求 $Y$ 的分布函数 $F_Y(y)$ 与密度函数 $f_Y(y)$。

独立核算与答案：由全概率公式
$F_Y(y)=\frac12P(Y\le y\mid X=1)+\frac12P(Y\le y\mid X=2)$，
分段得
$$F_Y(y)=\begin{cases}
0,&y<0,\\
\frac34y,&0\le y<1,\\
\frac12+\frac14y,&1\le y<2,\\
1,&y\ge2,
\end{cases}$$
且密度为分段函数
$f_Y(y)=\frac34$（$0\le y<1$）、$\frac14$（$1\le y<2$）、
$0$（其它）。
-/

/-- 解答题 3-2：混合测度为概率测度，其分布函数为 `cdfY32`，
且其密度为 `pdfY32`。 -/
abbrev p3_2_stmt : Prop :=
  IsProbabilityMeasure yLaw32 ∧
  (∀ y : ℝ, yLaw32.real (Set.Iic y) = cdfY32 y) ∧
  yLaw32 = volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY32 y))

end

end awesome_exams.ma212.midterm.y2021_spring.p3_2
