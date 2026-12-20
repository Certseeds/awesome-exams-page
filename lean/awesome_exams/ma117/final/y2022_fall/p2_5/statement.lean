module

public import awesome_exams.ma117.final.y2022_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_5

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-5 题（填空题）

原题面：若 $\displaystyle\int_0^1\frac{e^x}{x+1}\,dx=a$，则
$\displaystyle\int_0^1\frac{e^x}{(x+1)^2}\,dx=\underline{\quad\quad\quad}$。

答案：$a+1-\dfrac e2$。

命题 `p2_5_stmt` 断言：对任意满足 $I_{2,5,a}=a$ 的实数 $a$，
均有 $I_{2,5,b}=a+1-e/2$。
-/

/-- 第 2-5 题：若 $\int_0^1\frac{e^x}{x+1}dx=a$，则
$\int_0^1\frac{e^x}{(x+1)^2}dx=a+1-\frac e2$。 -/
abbrev p2_5_stmt : Prop :=
  ∀ a : ℝ, I2_5a = a → I2_5b = a + 1 - Real.exp 1 / 2

end

end awesome_exams.ma117.final.y2022_fall.p2_5
