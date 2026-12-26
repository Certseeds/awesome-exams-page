module

public import awesome_exams.ma102a.midterm.y2024_spring.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p3_2

@[expose] public section

/-!
# MA102a 2024 春 期中 3-2 小题命题

参考结论：$f(x)=(x-\frac{1}{2})^2D(x)$ 在 $[0,1]$ 上不可 Riemann（Darboux）积。
理由是任意小区间内下确界均为 $0$（无理数稠密），
而上确界等于 $(x-\frac{1}{2})^2$ 在该小区间上的最大值（有理数稠密），
故振幅和下界不低于 $\int_0^1 (x-\frac{1}{2})^2dx=\frac{1}{12}$。
-/

/-- 第 3-2 题：$f32$ 在 $[0,1]$ 上不是 Darboux（常义黎曼）可积的。 -/
abbrev p3_2_stmt : Prop :=
  ¬ IsDarbouxIntegrable f32 0 1

end

end awesome_exams.ma102a.midterm.y2024_spring.p3_2
