module

public import awesome_exams.ma212.final.y2020_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_1

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 填空题 2-1

原题面（经核对乙口袋白球数为 $2$ 只，原识别稿作 $\omega$）：
甲口袋有 2 只白球、4 只黑球；乙口袋有 2 只白球、3 只黑球。
从甲口袋任取一球放入乙口袋，然后从乙袋中任取一球，此时从乙袋中取出的是白球的概率为
$\underline{\quad\quad\quad}$。

独立核算：
设第一次从甲袋取到白球为事件 $W_1$，从乙袋最终取出白球为事件 $W_2$。
由全概率公式，乙袋原有 $m$ 只白球时：
$$
P(W_2)=\frac{2}{6}\cdot\frac{m+1}{m+4}
 +\frac{4}{6}\cdot\frac{m}{m+4}
=\frac{3m+1}{3m+12}.
$$
代入 $m=2$ 得 $P(W_2)=\frac{7}{18}$（代入甲袋转入白球后乙袋有 $3$ 白 $3$ 黑、不转入则 $2$ 白 $4$ 黑：
$\frac{2}{6}\cdot\frac{3}{6}+\frac{4}{6}\cdot\frac{2}{6}=\frac{1}{6}+\frac{4}{18}=\frac{7}{18}$）。

形式化模型：样本空间 `Fin 6 × Fin (ω+4)` 上的均匀计数概率测度；
前 2 个甲袋球为白球，转移后乙袋白球数为相应条件；事件 `event21 ω` 表示最终取到白球。
一般参数通式为 $\frac{3\omega+1}{3\omega+12}$；主命题 `p2_1_stmt` 同时给出
$\omega=2$ 的具体数值结果 $\frac{7}{18}$ 与参数化通式。

答案：$\dfrac{7}{18}$（一般参数 $\omega$ 时通式为 $\dfrac{3\omega+1}{3\omega+12}$）。
-/

/-- 第 2-1 题：上述两步抽样中，当乙袋原有 $2$ 只白球时取出白球的概率为
$\frac{7}{18}$；对一般参数 $\omega$ 概率通式为 $\frac{3\omega+1}{3\omega+12}$。 -/
abbrev p2_1_stmt : Prop :=
  (uniformMeasure : Measure (sampleSpace21 2)).real (event21 2) = 7 / 18 ∧
    ∀ ω : ℕ,
      (uniformMeasure : Measure (sampleSpace21 ω)).real (event21 ω) =
        (3 * (ω : ℝ) + 1) / (3 * (ω : ℝ) + 12)

end

end awesome_exams.ma212.final.y2020_spring.p2_1
