module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-2 的给定对象

原题面：袋中有 3 个白球和若干个同样大小的黑球，摸球 3 次。
若至少摸到一次白球的概率为 $19/27$，问袋中黑球个数。

独立核算与答案：记黑球数为 $n$。将“摸 3 次”理解为每次有放回且
各球等可能被摸到，则每次摸到白球的概率为 $3/(n+3)$，三次独立；
至少一次白球的概率为
$$1-\left(\frac{n}{n+3}\right)^3=\frac{19}{27}.$$
于是 $(n/(n+3))^3=8/27=(2/3)^3$，由非负实数立方单调，
$n/(n+3)=2/3$，解得 $n=6$。

注：若按无放回理解，$n=6$ 时三次全黑的概率为
$\binom63/\binom93=20/84=5/21\ne8/27$，与答案不符；
故题面“摸 3 次”按有放回独立抽取建模。

建模约定：把 $n+3$ 个球编号为 $\mathrm{Fin}\,(n+3)$，其中编号
$0,1,2$ 为白球（3 个），其余为黑球；`draws22 n` 为三次有放回
抽取的乘积均匀测度。
-/

/-- 三次有放回均匀抽取的测度。 -/
noncomputable def draws22 (n : ℕ) : Measure (Fin 3 → Fin (n + 3)) :=
  Measure.uniformOfFinset Finset.univ

/-- 三次抽取中至少摸到一次白球（编号小于 $3$）。 -/
def hasWhite22 (n : ℕ) (f : Fin 3 → Fin (n + 3)) : Prop :=
  ∃ i : Fin 3, (f i : ℕ) < 3

end

end awesome_exams.ma212.midterm.y2022_fall.p2_2
