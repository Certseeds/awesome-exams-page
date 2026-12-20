module

public import awesome_exams.ma117.final.y2021_fall.p5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p5

@[expose] public section

/-!
# MA117 2021 秋 期末 第 5 题（计算题）

原题面：若直线 $y=x$ 与曲线 $y=\log_a x$ 相切，求 $a$ 的值。

答案：$a=e^{1/e}$。

命题 `p5_stmt` 断言：对任意对数底 $a>0,\ a\ne1$，直线 $y=x$ 与曲线
$y=\log_a x$ 相切（即存在切点 $x>0$ 满足 $\log_a x=x$ 且导数为 $1$）
当且仅当 $a=e^{1/e}$。等价地，切点唯一为 $x=e$。
-/

/-- 第 5 题：$y=x$ 与 $y=\log_a x$ 相切当且仅当 $a=e^{1/e}$。 -/
abbrev p5_stmt : Prop :=
  ∀ a : ℝ, 0 < a → a ≠ 1 →
    ((∃ x : ℝ, 0 < x ∧ curve5 a x = x ∧ HasDerivAt (curve5 a) 1 x) ↔
      a = Real.exp (1 / Real.exp 1))

end

end awesome_exams.ma117.final.y2021_fall.p5
