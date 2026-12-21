module

public import awesome_exams.ma127.final.y2025_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_5

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-5

题面：设二元函数 $f(x,y)$ 的四条性质为

1. $f(x,y)$ 在 $(x_0,y_0)$ 连续；
2. $f(x,y)$ 在 $(x_0,y_0)$ 的偏导数连续；
3. $f(x,y)$ 在 $(x_0,y_0)$ 可微；
4. $f(x,y)$ 在 $(x_0,y_0)$ 的偏导数存在。

若 "$P\Rightarrow Q$" 表示性质 $P$ 蕴含性质 $Q$，则正确的是

- (A) $2\Rightarrow3\Rightarrow1$；
- (B) $3\Rightarrow2\Rightarrow1$；
- (C) $3\Rightarrow4\Rightarrow1$；
- (D) $3\Rightarrow1\Rightarrow4$。

独立核算：正确选项为 (A)。

- $2\Rightarrow3$：偏导数在一点附近存在且在该点连续，则由
  C¹（局部）判别法 $f$ 在该点可微；
- $3\Rightarrow1$：可微必连续；
- $3\Rightarrow2$ 不成立：例如
  $f(x,y)=(x^2+y^2)\sin\dfrac1{x^2+y^2}$（原点取 $0$）在原点可微，
  但偏导数在原点附近无界、不连续；
- $4\Rightarrow1$ 不成立：例如 $f(x,y)=\dfrac{2xy}{x^2+y^2}$（原点取 $0$）
  两偏导数在原点存在（均为 $0$），但沿 $y=x$ 不连续；
- $1\Rightarrow4$ 不成立：例如 $f(x,y)=|x|$ 在原点连续，但 $f_x$ 不存在。

故 (B)、(C)、(D) 均因其中一条蕴含不成立而被否定。
-/

/-- 1-5 题：选项 (A) 的两条蕴含关系成立，而 (B)(C)(D) 均不成立。 -/
abbrev p1_5_stmt : Prop :=
  OptionA15 ∧ ¬ OptionB15 ∧ ¬ OptionC15 ∧ ¬ OptionD15

end

end awesome_exams.ma127.final.y2025_spring.p1_5
