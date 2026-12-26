module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-2 的给定对象

原题面：设随机变量 $X$ 满足 $P\{X=1\}=P\{X=2\}=\frac12$。
在条件 $X=i$ 下，随机变量 $Y$ 服从均匀分布 $U(0,i)$（$i=1,2$）。
求 $Y$ 的分布函数 $F_Y(y)$ 与密度函数 $f_Y(y)$。

独立核算与答案：由全概率公式
$$F_Y(y)=\frac12P(Y\le y\mid X=1)+\frac12P(Y\le y\mid X=2).$$
分段计算得
$$F_Y(y)=\begin{cases}
0,&y<0,\\
\frac34 y,&0\le y<1,\\
\frac12+\frac14 y,&1\le y<2,\\
1,&y\ge2.
\end{cases}$$
求导得密度
$$f_Y(y)=\begin{cases}
\frac34,&0\le y<1,\\
\frac14,&1\le y<2,\\
0,&\text{其它}.
\end{cases}$$
端点取值不影响测度；`yLaw32` 为混合测度
$\frac12 U(0,1)+\frac12 U(0,2)$，`cdfY32`、`pdfY32` 为上述分段函数。
-/

/-- 开区间 $(a,b)$ 上的均匀概率测度（密度 $1/(b-a)$）。 -/
noncomputable def unifOpen32 (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (b - a)) • volume.restrict (Set.Ioo a b)

/-- $Y$ 的混合分布测度 $\frac12U(0,1)+\frac12U(0,2)$。 -/
noncomputable def yLaw32 : Measure ℝ :=
  ENNReal.ofReal ((1 : ℝ) / 2) • unifOpen32 (0 : ℝ) 1 +
    ENNReal.ofReal ((1 : ℝ) / 2) • unifOpen32 (0 : ℝ) 2

/-- $Y$ 的分布函数（分段表达式）。 -/
noncomputable def cdfY32 (y : ℝ) : ℝ :=
  if y < 0 then 0
  else if y < 1 then 3 * y / 4
  else if y < 2 then (1 : ℝ) / 2 + y / 4
  else 1

/-- $Y$ 的密度函数（分段表达式）。 -/
noncomputable def pdfY32 (y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y < 1 then (3 : ℝ) / 4
  else if 1 ≤ y ∧ y < 2 then (1 : ℝ) / 4
  else 0

end

end awesome_exams.ma212.midterm.y2021_spring.p3_2
