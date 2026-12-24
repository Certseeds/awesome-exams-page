module

public import awesome_exams.ma212.final.y2023_spring.p2_2.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-2

原题面：假设有两枚硬币，其中一枚是均匀的，另一枚是有偏差的（总是正面朝上）。
现从中随机选一枚硬币，抛掷此硬币一次后，再将其抛掷一次。若两次均正面朝上，
则此枚硬币为有偏差的概率为 $\underline{\quad\quad\quad}$。

独立计算：设 $B$ 为“选中有偏硬币”，$H$ 为“两次均正面朝上”。先验
$P(B)=P(B^c)=1/2$；似然 $P(H\mid B)=1$，$P(H\mid B^c)=1/4$。
由贝叶斯公式
$$P(B\mid H)=\frac{P(H\mid B)P(B)}
{P(H\mid B)P(B)+P(H\mid B^c)P(B^c)}
=\frac{\frac12}{\frac12+\frac12\cdot\frac14}
=\frac45.$$
答案：$\frac45$。
-/

/-- 2-2 题：给定两枚硬币模型，在两次均正面的条件下选中偏硬币的
条件概率为 $4/5$。 -/
abbrev p2_2_stmt : Prop :=
  IsProbabilityMeasure coinMeasure22 ∧
    coinMeasure22.real eventBothHeads22 = 5 / 8 ∧
    coinMeasure22.real (eventBothHeads22 ∩ eventBiased22) = 1 / 2 ∧
    coinMeasure22.real (eventBothHeads22 ∩ eventBiased22) /
      coinMeasure22.real eventBothHeads22 = 4 / 5

end

end awesome_exams.ma212.final.y2023_spring.p2_2
