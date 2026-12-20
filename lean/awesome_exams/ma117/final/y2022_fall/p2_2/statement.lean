module

public import awesome_exams.ma117.final.y2022_fall.p2_2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_2

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-2 题（填空题）

原题面：若 $f(x)=(1+x)(1+2x)\cdots(1+10x)$，则 $f'(0)=$
$\underline{\quad\quad\quad}$。

答案：$55=1+2+\cdots+10$。

命题 `p2_2_stmt` 断言 $f'(0)=55$。
-/

/-- 第 2-2 题：$f(x)=\prod_{k=1}^{10}(1+kx)$ 满足 $f'(0)=55$。 -/
abbrev p2_2_stmt : Prop :=
  deriv f2_2 0 = 55

end

end awesome_exams.ma117.final.y2022_fall.p2_2
