module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-2 的给定对象

原题面：有两个盒子，第一个盒子装有 2 个红球和 1 个白球，
第二个盒子装有红球白球各一半。从两个盒子中各取一球放在一起，
再从混合的两个球中取一球。
(1) 求取到红球的概率；
(2) 若已知取到红球，求从第一个盒子取出的球是红球的条件概率。

独立核算与答案：
(1) 从第一个盒子取红球概率为 $2/3$，从第二个盒子取红球概率为 $1/2$；
混合后取到的球等可能来自两个盒子，故
$$P(\text{红})=\frac12\left(\frac23+\frac12\right)=\frac7{12}.$$
(2) 记 $F$ 为“从盒 1 取出的球是红球”，$R$ 为“最终取到红球”。
由条件概率
$$P(F)=P(F\mid\text{选中盒 1 球})+P(F\mid\text{选中盒 2 球})$$
更直接地按联合结果计算：
$$P(F\cap R)=\frac23\cdot\frac34=\frac12,$$
其中给定盒 1 球红，最终球为红的概率为
$\frac12\cdot1+\frac12\cdot\frac12=\frac34$。于是
$$P(F\mid R)=\frac{1/2}{7/12}=\frac67.$$

建模约定：盒 1 三个球编号 $0,1,2$（$0,1$ 为红，$2$ 为白），
盒 2 两个球编号 $0,1$（$0$ 为红，$1$ 为白），最终选球编号
$0,1$（$0$ 选盒 1 的球，$1$ 选盒 2 的球）。共有
$3\cdot2\cdot2=12$ 个等可能结果。
-/

/-- 状态空间：盒 1 球选择 × 盒 2 球选择 × 最终选球。 -/
abbrev State32 := (Fin 3 × Fin 2) × Fin 2

/-- 盒 1 中编号 $i$ 的球是否红（$i=0,1$ 红，$i=2$ 白）。 -/
def box1Red32 (i : Fin 3) : Prop := (i : ℕ) < 2

/-- 盒 2 中编号 $j$ 的球是否红（$j=0$ 红，$j=1$ 白）。 -/
def box2Red32 (j : Fin 2) : Prop := (j : ℕ) = 0

/-- 从盒 1 取出的球是红球。 -/
def box1BallRed32 (ω : State32) : Prop := box1Red32 ω.1.1

/-- 从盒 2 取出的球是红球。 -/
def box2BallRed32 (ω : State32) : Prop := box2Red32 ω.1.2

/-- 最终从两个球中取出的球是红球。 -/
def finalRed32 (ω : State32) : Prop :=
  if (ω.2 : ℕ) = 0 then box1BallRed32 ω else box2BallRed32 ω

/-- 12 个等可能结果的均匀测度。 -/
noncomputable def spaceMeasure32 : Measure State32 :=
  Measure.uniformOfFinset Finset.univ

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb32 (A B : Set State32) : ℝ :=
  spaceMeasure32.real (A ∩ B) / spaceMeasure32.real B

end

end awesome_exams.ma212.midterm.y2022_fall.p3_2
