module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_3

open MeasureTheory Filter

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-3 的给定对象

原题面：从下列四个图中选出离散随机变量分布函数（c.d.f.）的图：
(A) $F$ 在 $0$ 与 $1$ 间振荡；
(B) $F$ 依次取 $0,1,2,\dots$；
(C) $f(0)=0$、$f(x)\to1$、$f'(x)\to0$、$f''(x)\to0$；
(D)
$$F_X(x)=\begin{cases}
x,&0\le x<0.5,\\
0.5,&0.5\le x<1,\\
x-0.5,&1\le x<1.5,\\
1,&x\ge1.5.
\end{cases}$$

独立核算与答案：合法分布函数必须取值于 $[0,1]$、单调不减、右连续，
且在 $-\infty$ 处趋于 $0$、在 $+\infty$ 处趋于 $1$。
(A) 不是单调函数；(B) 取到 $2>1$；(C) 描述的是密度函数的特征而非
分布函数；只有 (D) 满足全部条件。
具体地，(D) 的 $F$ 是区间 $[0,0.5]\cup[1,1.5]$ 上归一化均匀测度
（密度为 $1$，总质量 $1$）的分布函数。

注：回忆版题面写“for a discrete random variable”，但选项 (D) 实际是
连续型分布函数（没有跳点）。这里按题面唯一合法分布函数建模，
不依赖“离散”一词。
-/

/-- 选项 (D) 给出的分段分布函数，统一写成 $x\ge1.5$ 时取 $1$。 -/
noncomputable def cdf13 (x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x < (1 : ℝ) / 2 then x
  else if x < 1 then (1 : ℝ) / 2
  else if x < (3 : ℝ) / 2 then x - 1 / 2
  else 1

/-- 由密度 $1$ 在 $[0,1/2]\cup[1,3/2]$ 上给出的概率测度。 -/
noncomputable def measure13 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2))

/-- 分布函数的基本性质：单调、连续（从而右连续）、两端极限为 $0,1$。 -/
def IsCDF13 (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ Continuous F ∧
    Tendsto F Filter.atBot (nhds (0 : ℝ)) ∧
    Tendsto F Filter.atTop (nhds (1 : ℝ))

end

end awesome_exams.ma212.midterm.y2022_fall.p1_3
