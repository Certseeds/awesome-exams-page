module

public import awesome_exams.ma212.midterm.y2022_fall.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-2

原题面：袋中有 3 个白球和若干黑球，摸球 3 次。若至少一次摸到白球
的概率为 $19/27$，求黑球个数。

独立核算与答案：按有放回独立抽取，设黑球数为 $n$，则
$$1-\left(\frac{n}{n+3}\right)^3=\frac{19}{27}
\iff \left(\frac{n}{n+3}\right)^3=\frac{8}{27}
\iff n=6.$$
故黑球数为 $6$。
（若按无放回，$n=6$ 时概率不是 $19/27$；故按有放回解释。）
-/

/-- 填空题 2-2：在三次有放回抽取模型下，至少一次白球概率等于
$19/27$ 当且仅当黑球数为 $6$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ n : ℕ,
    IsProbabilityMeasure (draws22 n) ∧
    (draws22 n).real {f : Fin 3 → Fin (n + 3) | hasWhite22 n f} =
      1 - ((n : ℝ) / ((n : ℝ) + 3)) ^ 3 ∧
    ((draws22 n).real {f : Fin 3 → Fin (n + 3) | hasWhite22 n f} = 19 / 27 ↔
      n = 6)

end

end awesome_exams.ma212.midterm.y2022_fall.p2_2
