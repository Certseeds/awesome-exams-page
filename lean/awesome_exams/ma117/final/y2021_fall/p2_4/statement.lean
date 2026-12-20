module

public import awesome_exams.ma117.final.y2021_fall.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-4 题（填空题）

原题面：若 $\lim\limits_{x\to\infty}\left(\dfrac{x+a}{x-a}\right)^x=8$，
则 $a=\underline{\quad\quad\quad}$。

答案：$a=\dfrac32\ln 2$。

命题 `p2_4_stmt` 断言：对任意 $a\in\mathbb R$，
$\lim_{x\to+\infty}\left(\frac{x+a}{x-a}\right)^x=8$ 当且仅当
$a=\frac32\ln2$。因为对一切 $a$ 该极限都等于 $e^{2a}$（见 `defs.lean`），
故等价于 $e^{2a}=8$，唯一解 $a=\frac32\ln2$。
-/

/-- 第 2-4 题：该极限为 $8$ 当且仅当 $a=\frac32\ln2$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ a : ℝ,
    Tendsto (expr2_4 a) atTop (𝓝 (8 : ℝ)) ↔
      a = (3 / 2 : ℝ) * Real.log 2

end

end awesome_exams.ma117.final.y2021_fall.p2_4
