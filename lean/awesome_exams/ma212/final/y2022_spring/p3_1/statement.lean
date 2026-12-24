module

public import awesome_exams.ma212.final.y2022_spring.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-1 题

题面：同时掷两个不同颜色的骰子，观察其朝上的点数，记事件
$A=$“两个骰子的点数和等于 3”，$B=$“两个骰子的点数和等于 7”，
$C=$“至少有一个骰子的点数为 1”，求：
(1) $P(A\mid C)$；(2) $P(B\mid C)$；
(3) $A$ 和 $C$ 是否独立？说明理由。

独立核算：样本空间共 $36$ 个等可能有序结果。
- $A=\{(1,2),(2,1)\}$，共 $2$ 个结果，$P(A)=2/36=1/18$；
- $B=\{(1,6),(2,5),(3,4),(4,3),(5,2),(6,1)\}$，共 $6$ 个结果，
  $P(B)=6/36=1/6$；
- $C$ 为至少一个点数为 $1$，共 $6+6-1=11$ 个结果，$P(C)=11/36$；
- $A\cap C=A$，故 $P(A\mid C)=\dfrac{2/36}{11/36}=\dfrac{2}{11}$；
- $B\cap C=\{(1,6),(6,1)\}$，共 $2$ 个结果，故
  $P(B\mid C)=\dfrac{2/36}{11/36}=\dfrac{2}{11}$；
- 对独立性：
  $P(A\cap C)=P(A)=1/18$，而
  $P(A)P(C)=\dfrac1{18}\cdot\dfrac{11}{36}=\dfrac{11}{648}\ne\dfrac{36}{648}=\dfrac1{18}$，
  故 $A$ 与 $C$ 不独立（也可由 $P(A\mid C)=2/11\ne1/18=P(A)$ 看出）。

答案：(1) $\dfrac{2}{11}$；(2) $\dfrac{2}{11}$；(3) 不独立。
-/

/-- 3-1(1)：$P(A\mid C)=2/11$。 -/
abbrev p3_1_1_stmt : Prop :=
  condProb31 dieMeasure31 eventA31 eventC31 = 2 / 11

/-- 3-1(2)：$P(B\mid C)=2/11$。 -/
abbrev p3_1_2_stmt : Prop :=
  condProb31 dieMeasure31 eventB31 eventC31 = 2 / 11

/-- 3-1(3)：$P(A)=1/18$、$P(C)=11/36$，且 $A$ 与 $C$ 不独立。 -/
abbrev p3_1_3_stmt : Prop :=
  prob31 dieMeasure31 eventA31 = 1 / 18 ∧
    prob31 dieMeasure31 eventC31 = 11 / 36 ∧
    ¬ indepEvents31 dieMeasure31 eventA31 eventC31

/-- 第 3-1 题：三个小问的合取。 -/
abbrev p3_1_stmt : Prop :=
  p3_1_1_stmt ∧ p3_1_2_stmt ∧ p3_1_3_stmt

end

end awesome_exams.ma212.final.y2022_spring.p3_1
