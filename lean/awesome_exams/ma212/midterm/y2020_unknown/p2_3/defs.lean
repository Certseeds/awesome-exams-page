module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-3 的给定对象

题面：抛一枚硬币 5 次，求至少出现 2 次正面且至少出现 2 次反面的概率。

答案：$5/8$。抛掷 5 次时，正面数只能为 $0,1,2,3,4,5$；至少 2 次正面且
至少 2 次反面等价于正面数 $H\in\{2,3\}$。故
$$P=\frac{\binom52+\binom53}{2^5}
=\frac{10+10}{32}=\frac{20}{32}=\frac58.$$

形式化约定：以 `Fin 5 → Bool` 表示 5 次抛掷结果（`true` 表示正面），
均匀分布由 `Measure.uniformOfFinset Finset.univ` 给出。
-/

/-- 5 次抛硬币结果空间上的均匀概率测度。 -/
noncomputable def coinTossMeasure23 : Measure (Fin 5 → Bool) :=
  Measure.uniformOfFinset Finset.univ

/-- 5 次抛掷中出现正面的次数。 -/
def heads23 (r : Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 => r i = true)).card

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_3
