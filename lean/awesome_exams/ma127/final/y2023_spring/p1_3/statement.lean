module

public import awesome_exams.ma127.final.y2023_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_3

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-3

题面：级数
$$\sum_{n=1}^{\infty}\left(1-\frac{a}{n}\right)^{n^{2}}$$

- (A) 对任意实数 $a$ 都收敛
- (B) 当 $a\in(-1,1)$ 时收敛
- (C) 当 $a$ 为任意正实数时收敛
- (D) 当 $a$ 为任意负实数时收敛

独立计算：$a=0$ 时通项恒为 $1$，发散；$a<0$ 时
$1-a/n>1$，故通项大于 $1$，发散；$a>0$ 时
$\log\left(1-\frac a n\right)^{n^2}
 =n^2\log\left(1-\frac a n\right)
 =-a n-\frac{a^2}{2}+O(n^{-1})$，
通项按指数衰减，故级数绝对收敛。因此级数收敛当且仅当 $a>0$。
正确选项为 (C)。
-/

/-- 1-3 题：该级数按通常部分和收敛当且仅当 $a>0$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ a : ℝ, convergesAt13 a ↔ 0 < a

end

end awesome_exams.ma127.final.y2023_spring.p1_3
