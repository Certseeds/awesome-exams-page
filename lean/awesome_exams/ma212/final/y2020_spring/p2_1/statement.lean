module

public import awesome_exams.ma212.final.y2020_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_1

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 填空题 2-1

原题面：甲口袋有 2 只白球、4 只黑球；乙口袋有 $\omega$ 只白球、3 只黑球。
从甲口袋任取一球放入乙口袋，然后从乙袋中任取一球，此时从乙袋中取出的是白球的概率为
$\underline{\quad\quad\quad}$。

独立核算：
设第一次从甲袋取到白球为事件 $W_1$，从乙袋最终取出白球为事件 $W_2$。
由全概率公式：
$$
P(W_2)=P(W_1)P(W_2\mid W_1)+P(\overline{W_1})P(W_2\mid\overline{W_1})
=\frac{2}{6}\cdot\frac{\omega+1}{\omega+4}
 +\frac{4}{6}\cdot\frac{\omega}{\omega+4}
=\frac{2(\omega+1)+4\omega}{6(\omega+4)}
=\frac{6\omega+2}{6\omega+24}
=\frac{3\omega+1}{3\omega+12}.
$$
形式化模型：样本空间 `Fin 6 × Fin (ω+4)` 上的均匀计数概率测度；
前 2 个甲袋球为白球，转移后乙袋白球数为相应条件；事件 `event21 ω` 表示最终取到白球。
因此概率恰为
$\frac{2(\omega+1)+4\omega}{6(\omega+4)}=\frac{3\omega+1}{3\omega+12}$。

答案：$\dfrac{3\omega+1}{3\omega+12}$。
-/

/-- 第 2-1 题：上述两步抽样中，从乙袋取出白球的概率为
$\frac{3\omega+1}{3\omega+12}$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ ω : ℕ,
    (uniformMeasure : Measure (sampleSpace21 ω)).real (event21 ω) =
      (3 * (ω : ℝ) + 1) / (3 * (ω : ℝ) + 12)

end

end awesome_exams.ma212.final.y2020_spring.p2_1
