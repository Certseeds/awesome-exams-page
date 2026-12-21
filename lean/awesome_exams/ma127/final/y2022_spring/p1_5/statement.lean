module

public import awesome_exams.ma127.final.y2022_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_5

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-5

题面：$\displaystyle\int_0^1\int_y^1 \frac{\cos x}{x}\,dx\,dy=$

- (A) $\cos 1$
- (B) $\sin 1$
- (C) $1-\cos 1$
- (D) $1-\sin 1$

正确选项为 (B)：交换积分次序得
$\int_0^1\int_0^x \frac{\cos x}{x}\,dy\,dx
 =\int_0^1\cos x\,dx=\sin 1$。
-/

/-- 1-5 题：该累次积分的值为 $\sin 1$。 -/
abbrev p1_5_stmt : Prop :=
  iterated5 = Real.sin 1

end

end awesome_exams.ma127.final.y2022_spring.p1_5
