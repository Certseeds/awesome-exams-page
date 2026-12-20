module

public import awesome_exams.ma117.final.y2021_fall.p2_1.defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_1

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-1 题（填空题）

原题面：若 $f(x)=(x^2+1)(x^2+2)(x^2+3)(x^2+4)$，则
$f^{(6)}(0)=\underline{\quad\quad\quad}$。

答案：$7200$。

命题 `p2_1_stmt` 用 `iteratedDeriv 6 f2_1 0` 精确断言六阶导数在 $0$ 处的值为
$7200$：展开知 $f(x)=x^8+10x^6+35x^4+50x^2+24$，
$f^{(6)}(0)=10\cdot 6!=7200$。
-/

/-- 第 2-1 题：$f^{(6)}(0)=7200$。 -/
abbrev p2_1_stmt : Prop :=
  iteratedDeriv 6 f2_1 0 = (7200 : ℝ)

end

end awesome_exams.ma117.final.y2021_fall.p2_1
