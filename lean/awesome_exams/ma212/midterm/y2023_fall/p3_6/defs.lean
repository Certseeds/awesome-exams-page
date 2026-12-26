module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-6 的给定对象

原题面：设 $X,Y$ 相互独立，$X\sim U(0,1)$、$Y\sim U(0,2)$。
(1) 求 $P(X\le Y)$；
(2) 求 $Z=X+Y$ 的分布函数。

独立核算与答案：联合密度为 $1/2$（在 $(0,1)\times(0,2)$ 上）。
(1) 区域 $x\le y$ 在矩形 $(0,1)\times(0,2)$ 内面积为 $3/2$，
故 $P(X\le Y)=\frac12\cdot\frac32=\frac34$。
(2) 对 $z\in\mathbb R$，
$$F_Z(z)=\begin{cases}
0,&z<0,\\
\dfrac{z^2}{4},&0\le z\le1,\\
\dfrac z2-\dfrac14,&1\le z\le2,\\
1-\dfrac{(3-z)^2}{4},&2\le z\le3,\\
1,&z\ge3.
\end{cases}$$
（边界点取值任意；此处按分段给出的连续拼接值。）

建模说明：`rect36` 为矩形 $[0,1]\times[0,2]$；
`uniform36` 为归一化均匀测度 $\frac12\operatorname{volume}_{|rect36}$；
`lawZ36` 为和 $X+Y$ 的推前分布；`cdfZ36` 为上述分段函数。
-/

/-- 矩形 $[0,1]\times[0,2]$。 -/
def rect36 : Set (ℝ × ℝ) :=
  (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 2)

/-- 矩形 $[0,1]\times[0,2]$ 上归一化的均匀概率测度（密度 $1/2$）。 -/
noncomputable def uniform36 : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict rect36

/-- $Z=X+Y$ 的分布测度。 -/
noncomputable def lawZ36 : Measure ℝ :=
  uniform36.map (fun p : ℝ × ℝ => p.1 + p.2)

/-- 分段给出的 $Z=X+Y$ 分布函数。 -/
noncomputable def cdfZ36 (z : ℝ) : ℝ :=
  if z < 0 then 0
  else if z ≤ 1 then z ^ 2 / 4
  else if z ≤ 2 then z / 2 - 1 / 4
  else if z ≤ 3 then 1 - (3 - z) ^ 2 / 4
  else 1

end

end awesome_exams.ma212.midterm.y2023_fall.p3_6
