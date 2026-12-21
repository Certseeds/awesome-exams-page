module

public import awesome_exams.ma127.final.y2020_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p1_2

@[expose] public section

/-!
# MA127 2020 春 期末 1-2（判断题）

原题面：若 $f(x,y)=\sin x+\sin y$，则对任意方向 $u$，$f(x,y)$ 的方向导数
满足 $-\sqrt2\le D_u f(x,y)\le\sqrt2$。

结论：正确（T）。

计算：沿单位方向 $u=(u_1,u_2)$（$u_1^2+u_2^2=1$），
$$D_u f=\cos x\cdot u_1+\cos y\cdot u_2,$$
故 $|D_u f|\le |u_1|+|u_2|\le\sqrt2$。

形式化口径：题面“任意方向”取单位向量，即显式条件 $u_1^2+u_2^2=1$；
否则方向导数随向量长度缩放，该界不成立。
-/

/-- 第 1-2 题：对任意 $(x,y)\in\mathbb R^2$ 与任意单位方向 $u=(u_1,u_2)$，
方向导数 $D_u f(x,y)$ 满足 $-\sqrt2\le D_u f(x,y)\le\sqrt2$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ x y u1 u2 : ℝ, u1 ^ 2 + u2 ^ 2 = 1 →
    -(Real.sqrt 2) ≤ dirDeriv1_2 x y u1 u2 ∧
      dirDeriv1_2 x y u1 u2 ≤ Real.sqrt 2

end

end awesome_exams.ma127.final.y2020_spring.p1_2
