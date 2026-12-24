module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-6 的给定对象

题面：设 $(X,Y)$ 为从方形区域 $0\le X\le2,\ 0\le Y\le2$ 内随机均匀抽取的一点，
令 $Z=\max\{X,Y\}$，求 $Z$ 的累积分布函数在 $1$ 处的值 $F_Z(1)$。

`squareMeasure26` 是正方形 $[0,2]^2$ 上归一化的面积测度（总面积 $4$，故乘
$1/4$）；`zVal26` 为 $Z=\max(X,Y)$；`cdfZ26 t` 为分布函数
$F_Z(t)=P(Z\le t)$。
-/

/-- 正方形 $[0,2]\times[0,2]$ 上的均匀概率测度（面积归一化 $1/4$）。 -/
noncomputable def squareMeasure26 : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 4 : ℝ) •
    (volume.restrict ((Set.Icc (0 : ℝ) 2) ×ˢ (Set.Icc (0 : ℝ) 2)))

/-- 随机变量 $Z=\max(X,Y)$。 -/
noncomputable def zVal26 (p : ℝ × ℝ) : ℝ := max p.1 p.2

/-- $Z$ 的累积分布函数 $F_Z(t)=P(Z\le t)$。 -/
noncomputable def cdfZ26 (t : ℝ) : ℝ :=
  squareMeasure26.real {p : ℝ × ℝ | zVal26 p ≤ t}

end

end awesome_exams.ma212.final.y2023_spring.p2_6
