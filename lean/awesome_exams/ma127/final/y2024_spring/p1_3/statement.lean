module

public import awesome_exams.ma127.final.y2024_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_3

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-3

题面：若 $f(x,y)$ 在 $(0,0)$ 可微且 $\nabla f(0,0)=2i+j$，
则下列哪个值不可能成为 $f(x,y)$ 在 $(0,0)$ 的方向导数？

- (A) $\sqrt5$；
- (B) $-\sqrt5$；
- (C) $\sqrt5-1$；
- (D) $-\sqrt5-1$。

独立核算：对单位方向 $u=(u_1,u_2)$，可微性给出
$$D_u f(0,0)=\nabla f(0,0)\cdot u=2u_1+u_2.$$
由 Cauchy–Schwarz 不等式 $|2u_1+u_2|\le\sqrt5$，且等号在
$u=\pm(2,1)/\sqrt5$ 处取得；又 $2u_1+u_2$ 在单位圆上连续，
故其取值集合恰为 $[-\sqrt5,\sqrt5]$。于是 $\sqrt5$、$-\sqrt5$、
$\sqrt5-1$ 均可取得，而 $-\sqrt5-1<-\sqrt5$ 不可能取得。
正确选项为 (D)。
-/

/-- 1-3 题：$\sqrt5,-\sqrt5,\sqrt5-1$ 可能是方向导数，而 $-\sqrt5-1$ 不可能。 -/
abbrev p1_3_stmt : Prop :=
  IsPossibleValue13 (Real.sqrt 5) ∧
    IsPossibleValue13 (-Real.sqrt 5) ∧
      IsPossibleValue13 (Real.sqrt 5 - 1) ∧
        ¬ IsPossibleValue13 (-Real.sqrt 5 - 1)

end

end awesome_exams.ma127.final.y2024_spring.p1_3
