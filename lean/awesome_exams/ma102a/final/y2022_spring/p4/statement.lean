module

public import awesome_exams.ma102a.final.y2022_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p4

@[expose] public section

/-!
# MA102a 2022 春 期末 第 4 题（本题满分 10 分）

原题面：计算
$$I=\iint_D(x^2y^2+xy)\,dx\,dy,\qquad
D=\{(x,y):|x|+|y|\le1\}.$$

形式化约定：

- `diamond` 与 `I4` 在 `defs.lean` 中定义；`I4` 是 $D$ 上关于乘积 Lebesgue
  测度的集合积分。
- 结论为精确值 $I=\frac1{45}$。
-/

/-- 第 4 题命题：$D$ 上的二重积分等于 $1/45$。 -/
abbrev p4_stmt : Prop :=
  I4 = 1 / 45

end

end awesome_exams.ma102a.final.y2022_spring.p4
