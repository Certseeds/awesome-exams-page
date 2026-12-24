module

public import awesome_exams.ma212.final.y2021_fall.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_2

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-2

原题面：为从 2 个次品、8 个正品的 10 个产品中将 2 个次品挑出，随机地从中
逐个测试，则不超过 4 次测试就把两个挑出的概率为 ______。

独立核算与答案：随机逐个测试等价于把 2 个次品在 10 个测试位置中随机放置；
所有有序位置对共有 $10\cdot 9=90$ 个等可能情形，而两个次品均在前 4 个测试
位置的情形有 $4\cdot 3=12$ 个。故所求概率为
$$\frac{12}{90}=\frac{2}{15}.$$
-/

/-- 2-2 题：不超过 4 次测试即挑出两个次品的概率为 $\frac{2}{15}$。 -/
abbrev p2_2_stmt : Prop :=
  (earlyPairs10.card : ℝ) / (orderedPairs10.card : ℝ) = (2 : ℝ) / 15

end

end awesome_exams.ma212.final.y2021_fall.p2_2
