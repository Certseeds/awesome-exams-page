module

public import awesome_exams.ma117.final.y2020_fall.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_1

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-1 题（选择题）

原题面：方程 $x^3-3x+3=0$ 的实根个数是（ ）。
选项：(A) 0，(B) 1，(C) 2，(D) 3。

正确选项：(B) 1。

命题 `p1_1_stmt` 断言方程 $x^3-3x+3=0$ 在 $\mathbb{R}$ 中恰有一个根（`∃!`）。
由 `poly1_1` 的导数分析：极大值 $p(-1)=5>0$、极小值 $p(1)=1>0$，且
$x\to-\infty$ 时 $p(x)\to-\infty$，故恰有一个实根。
-/

/-- 第 1-1 题：方程 $x^3-3x+3=0$ 恰有一个实根（对应选项 (B)）。 -/
abbrev p1_1_stmt : Prop :=
  ∃! x : ℝ, poly1_1 x = 0

end

end awesome_exams.ma117.final.y2020_fall.p1_1
