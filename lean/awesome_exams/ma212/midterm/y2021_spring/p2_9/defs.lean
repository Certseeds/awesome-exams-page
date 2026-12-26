module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-9 的给定对象

原题面：设两个独立随机变量 $X,Y$ 均服从均匀分布 $U[0,3]$，
则 $P\{\max\{X,Y\}\le1\}=\underline{\quad\quad\quad}$。

独立核算与答案：$[0,3]$ 上均匀分布的密度为 $1/3$，故
$P(X\le1)=P(Y\le1)=\frac13$。由独立性，
$$P(\max\{X,Y\}\le1)=P(X\le1,\ Y\le1)
=P(X\le1)P(Y\le1)=\left(\frac13\right)^2=\frac19.$$

建模约定：`uniform03_29` 为密度 $\frac13\mathbf 1_{[0,3]}$
关于 Lebesgue 测度的加权限制测度，`joint29` 为其乘积测度。
-/

/-- $[0,3]$ 上的均匀概率测度（密度 $1/3$）。 -/
noncomputable def uniform03_29 : Measure ℝ :=
  ENNReal.ofReal ((1 : ℝ) / 3) • volume.restrict (Set.Icc (0 : ℝ) 3)

/-- 独立 $X,Y\sim U[0,3]$ 的联合分布测度。 -/
noncomputable def joint29 : Measure (ℝ × ℝ) :=
  uniform03_29.prod uniform03_29

end

end awesome_exams.ma212.midterm.y2021_spring.p2_9
