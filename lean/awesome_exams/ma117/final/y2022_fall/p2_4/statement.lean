module

public import awesome_exams.ma117.final.y2022_fall.p2_4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_4

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-4 题（填空题）

原题面：若 $f(x)=\arctan\dfrac{1+x}{1-x}$，则 $f'(0)=$
$\underline{\quad\quad\quad}$。

答案：1。

命题 `p2_4_stmt` 断言 $f'(0)=1$。
-/

/-- 第 2-4 题：$f(x)=\arctan\frac{1+x}{1-x}$ 的 $f'(0)=1$。 -/
abbrev p2_4_stmt : Prop :=
  deriv f2_4 0 = 1

end

end awesome_exams.ma117.final.y2022_fall.p2_4
