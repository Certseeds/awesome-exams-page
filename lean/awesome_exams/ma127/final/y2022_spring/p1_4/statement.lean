module

public import awesome_exams.ma127.final.y2022_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_4

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-4

题面：设 $a$ 为常数，则级数
$$\sum_{n=1}^{\infty}\left(\frac{\sin(an)}{n^2}+\frac{(-1)^n}{n+1}\right)$$

- (A) 绝对收敛
- (B) 条件收敛
- (C) 发散
- (D) 收敛性依赖 $a$ 的取值

正确选项为 (B)：对任意 $a$，
$\sum \sin(an)/n^2$ 绝对收敛，$\sum (-1)^n/(n+1)$ 由 Leibniz 判别法收敛，
二者之和收敛；又由三角不等式
$\left|\frac{\sin(an)}{n^2}+\frac{(-1)^n}{n+1}\right|
 \ge \frac1{n+1}-\frac1{n^2}$，
绝对值级数发散，故对一切 $a$ 都是条件收敛。
-/

/-- 1-4 题：对任意常数 $a$，该级数条件收敛。 -/
abbrev p1_4_stmt : Prop :=
  ∀ a : ℝ, ConvergesConditionally (seriesTerm a)

end

end awesome_exams.ma127.final.y2022_spring.p1_4
