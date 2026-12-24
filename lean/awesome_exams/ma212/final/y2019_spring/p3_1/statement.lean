module

public import awesome_exams.ma212.final.y2019_spring.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_1

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-1

原题面：有朋友自远方来，他乘火车、轮船、汽车、飞机来的概率分别是
$0.3,0.2,0.1,0.4$。如果他乘火车、轮船、汽车，则迟到的概率分别是
$\frac14,\frac13,\frac1{12}$，而乘飞机不会迟到。可他迟到了，问他是
乘火车来的概率为多少？

独立计算与答案：**$\frac12$**（Bayes 公式）。

设 $A$ 为“乘火车来”，$B$ 为“迟到”。由全概率公式：
$$P(B)=\frac3{10}\cdot\frac14+\frac15\cdot\frac13
       +\frac1{10}\cdot\frac1{12}+\frac25\cdot0
 =\frac3{40}+\frac1{15}+\frac1{120}
 =\frac{9+8+1}{120}=\frac3{20}.$$
又
$$P(A\cap B)=\frac3{10}\cdot\frac14=\frac3{40}.$$
故
$$P(A\mid B)=\frac{P(A\cap B)}{P(B)}
 =\frac{3/40}{3/20}=\frac12.$$

形式化命题 `p3_1_stmt` 断言：在严格构造的有限联合分布 `μ3_1` 下，
迟到概率为 $3/20$、乘火车且迟到概率为 $3/40$、条件概率
`condTrainGivenLate` 为 $1/2$。
-/

/-- 第 3-1 题：$P(\text{迟到})=3/20$，$P(\text{火车}\cap\text{迟到})=3/40$，
且 $P(\text{火车}\mid\text{迟到})=1/2$。 -/
abbrev p3_1_stmt : Prop :=
  μ3_1.real eventLate = 3 / 20 ∧
  μ3_1.real (eventTrain ∩ eventLate) = 3 / 40 ∧
  condTrainGivenLate = 1 / 2

end

end awesome_exams.ma212.final.y2019_spring.p3_1
