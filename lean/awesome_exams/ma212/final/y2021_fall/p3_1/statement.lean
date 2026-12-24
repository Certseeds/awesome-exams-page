module

public import awesome_exams.ma212.final.y2021_fall.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_1

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-1

原题面：将 3 个一样的球随机地放入 4 个杯子中去，求杯中球的最大个数分别为
$1,2,3$ 的概率。

独立核算与答案：每个球独立等概率地落入 4 个杯子（样本空间 `Fin 3 → Fin 4`，
共 $4^3 = 64$ 个等可能基本事件）：
- 最大数为 $1$：$\frac{4 \times 3 \times 2}{64} = \frac{24}{64} = \frac{3}{8}$；
- 最大数为 $2$：$\frac{4 \times 3 \times \binom{3}{2}}{64} = \frac{36}{64} = \frac{9}{16}$；
- 最大数为 $3$：$\frac{4}{64} = \frac{1}{16}$。
-/

/-- 3-1 题：杯中球的最大个数分别为 $1,2,3$ 的概率为
$\frac{3}{8},\ \frac{9}{16},\ \frac{1}{16}$。 -/
abbrev p3_1_stmt : Prop :=
  prob31 1 = (3 : ℝ) / 8 ∧
  prob31 2 = (9 : ℝ) / 16 ∧
  prob31 3 = (1 : ℝ) / 16

end

end awesome_exams.ma212.final.y2021_fall.p3_1
