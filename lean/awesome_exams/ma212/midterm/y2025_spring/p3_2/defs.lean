module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_2

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-2 的给定对象

原题面：设 $E$ 和 $F$ 是某试验样本空间中互不相容的事件，$E$ 发生概率为
$P_1$，$F$ 发生概率为 $P_2$。重复做该试验直到 $E$ 和 $F$ 有一个发生。
问样本空间是什么？$E$ 在 $F$ 之前发生的概率是多少？

独立核算与答案：每次试验中事件 $E,F$ 互斥，故每次除 $E,F$ 外尚可“均不发生”，
其概率为 $1-P_1-P_2$（由互斥性 $P_1+P_2\le1$）。重复试验的样本空间可写成
$$\{E,\ F,\ GE,\ GF,\ GGE,\ GGF,\ldots\},$$
其中 $G$ 表示本次试验 $E,F$ 均未发生；更形式地，样本点是首次发生
$E$ 或 $F$ 之前的 $k$ 个 $G$ 加上最后的 $E$ 或 $F$，$k=0,1,2,\ldots$。
若各次试验独立，
$$P(E\text{ 先于 }F)
=\sum_{k=0}^{\infty}(1-P_1-P_2)^k P_1
=\frac{P_1}{1-(1-P_1-P_2)}
=\frac{P_1}{P_1+P_2}.$$
这里 $0<P_1,P_2$ 且 $P_1+P_2\le1$，公比 $1-P_1-P_2\in[0,1)$。

建模约定：`geomProb32 P1 P2 k` 是首次在 $E\cup F$ 中发生 $E$ 且此前 $k$ 次
均为 $G$ 的概率项。样本空间本身按题面用文字描述，形式命题只断言几何级数
求和的概率。
-/

/-- 前 $k$ 次均未发生 $E\cup F$ 且第 $k+1$ 次发生 $E$ 的概率项
$(1-P_1-P_2)^k P_1$。 -/
def geomProb32 (P1 P2 : ℝ) (k : ℕ) : ℝ :=
  (1 - P1 - P2) ^ k * P1

end

end awesome_exams.ma212.midterm.y2025_spring.p3_2
