module

public import awesome_exams.ma127.final.y2025_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_1

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-1

题面：向量场
$F=\langle xy^2,\ ye^{z},\ x\ln(1+z^2)\rangle$ 在点 $(1,1,0)$ 处的散度是

- (A) $-1$；
- (B) $0$；
- (C) $1$；
- (D) $2$。

独立核算：
$$\nabla\cdot F=y^2+e^z+\frac{2xz}{1+z^2}.$$
在 $(1,1,0)$ 处为 $1+1+0=2$，故正确选项为 (D)。
-/

/-- 1-1 题：向量场在 $(1,1,0)$ 处的散度等于 $2$（选项 (D)）。 -/
abbrev p1_1_stmt : Prop :=
  divF11 point11 = 2

end

end awesome_exams.ma127.final.y2025_spring.p1_1
