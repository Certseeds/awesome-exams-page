module

public import awesome_exams.ma127.final.y2020_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p1_3

@[expose] public section

/-!
# MA127 2020 春 期末 1-3（判断题）

原题面：若 $u\ne0$，且 $u\times v=u\times w$、$u\cdot v=u\cdot w$，
则 $v=w$。

结论：正确（T）。

理由：令 $z=v-w$。条件给出 $u\times z=0$ 且 $u\cdot z=0$。
前者说明 $z$ 平行于 $u$，后者说明 $z$ 垂直于 $u$，故 $z=0$，即 $v=w$。
-/

/-- 第 1-3 题：若非零向量 $u$ 满足 $u\times v=u\times w$ 且 $u\cdot v=u\cdot w$，
则 $v=w$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ u v w : Vec3,
    u ≠ 0 → cross3 u v = cross3 u w → dot3 u v = dot3 u w → v = w

end

end awesome_exams.ma127.final.y2020_spring.p1_3
