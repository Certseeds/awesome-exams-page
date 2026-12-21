module

public import awesome_exams.ma127.final.y2020_spring_2.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_1

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）2-1（选择题）

原题面：若 $|u|=2,\ |v|=\sqrt2,\ u\cdot v=2$，则 $|u\times v|$ 为
(A) $2$，(B) $2\sqrt2$，(C) $\frac{\sqrt2}{2}$，(D) $1$。

计算：$|u\times v|^{2}=|u|^{2}|v|^{2}-(u\cdot v)^{2}
=4\cdot2-4=4$，故 $|u\times v|=2$，正确选项为 (A)。

本命题对任意满足题设的 $u,v\in\mathbb R^{3}$ 断言 $|u\times v|=2$。
-/

/-- 2-1：在题设条件下 $|u\times v|=2$（选项 (A)）。 -/
abbrev p2_1_stmt : Prop :=
  ∀ u v : Vec3,
    normVec u = 2 →
    normVec v = Real.sqrt 2 →
    dotVec u v = 2 →
    normVec (crossVec u v) = 2

end

end awesome_exams.ma127.final.y2020_spring_2.p2_1
