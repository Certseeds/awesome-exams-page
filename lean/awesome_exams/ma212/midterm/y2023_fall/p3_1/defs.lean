module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-1 的给定对象

原题面：设样本空间为 $\Omega$，事件 $A,B$ 发生的概率分别为 $0.4$ 与 $0.7$。
(1) $A$ 与 $B$ 互斥吗？证明你的答案；
(2) 若 $A\cup B=\Omega$，$A$ 与 $B$ 独立吗？证明你的答案；
(3) 考虑几何概型：$\Omega=[0,1]$ 为单位区间，$A=[0,0.4]$、
$B=[a,b]$，其中 $0\le a\le b\le1$。若 $A$ 与 $B$ 独立，
求 $a,b$ 的值。

独立核算与答案：
(1) 不互斥。由容斥与 $P(A\cup B)\le1$，
$P(A\cap B)=P(A)+P(B)-P(A\cup B)\ge0.4+0.7-1=0.1>0$，
故 $A\cap B\ne\varnothing$。
(2) 不独立。若 $A\cup B=\Omega$，则
$P(A\cap B)=0.4+0.7-1=0.1$，而
$P(A)P(B)=0.4\times0.7=0.28\ne0.1$。
(3) 设非退化 $a<b$。此时
$P(A)=2/5$、$P(B)=b-a$。若 $a\ge2/5$，则 $P(A\cap B)=0$
而 $P(A)P(B)>0$，不独立；故 $a<2/5$。若 $b\le2/5$，则
$P(A\cap B)=b-a=(2/5)(b-a)$ 迫使 $b=a$，与 $a<b$ 矛盾；
故 $b>2/5$，此时 $A\cap B=[a,2/5]$，独立性条件
$2/5-a=(2/5)(b-a)$ 化简为
$$b=1-\frac32 a,\qquad 0\le a<\frac25.$$
反之该关系确实给出独立性。另有退化情形 $a=b$：$B=\{a\}$，
$P(B)=0$，$P(A\cap B)=0=P(A)P(B)$，故对任意 $0\le a\le1$
均独立。因此回忆版题目在没有额外条件时解为一族
$b=1-3a/2\ (0\le a<0.4)$ 加上全部退化情形 $a=b$。

建模说明：`unitMeasure31` 为 $[0,1]$ 上的单位均匀测度（限制的 Lebesgue
测度）；`intervalA31`、`intervalB31` 为区间 $A,B$；
`indepGeom31` 为几何概型下的事件独立性条件
$P(A\cap B)=P(A)P(B)$。
-/

/-- $[0,1]$ 上限制的 Lebesgue 概率测度。 -/
noncomputable def unitMeasure31 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- 几何概型中的事件 $A=[0,2/5]$（即 $[0,0.4]$）。 -/
noncomputable def intervalA31 : Set ℝ := Set.Icc (0 : ℝ) (2 / 5)

/-- 几何概型中的事件 $B=[a,b]$。 -/
def intervalB31 (a b : ℝ) : Set ℝ := Set.Icc a b

/-- $A$ 与 $B$ 在单位区间几何概型下独立：$P(A\cap B)=P(A)P(B)$。 -/
noncomputable def indepGeom31 (a b : ℝ) : Prop :=
  unitMeasure31.real (intervalA31 ∩ intervalB31 a b) =
    unitMeasure31.real intervalA31 * unitMeasure31.real (intervalB31 a b)

end

end awesome_exams.ma212.midterm.y2023_fall.p3_1
