module

public import awesome_exams.ma127.midterm.y2023_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p3

@[expose] public section

/-!
# MA127 2023 春 期中 第三题

原题面：对级数 $\displaystyle\sum_{n=1}^{\infty}\frac{\ln n}{n}(x-1)^n$，
- 3-1：求其收敛区间；
- 3-2：$x$ 取何值时级数绝对收敛、条件收敛？

答案：
- 3-1：收敛区间为 $[0,2)$。比值判别法给出收敛半径 $R=1$；
  $x=0$ 时 $\sum(-1)^n\frac{\ln n}{n}$ 由 Leibniz 判别法收敛，
  $x=2$ 时 $\sum\frac{\ln n}{n}$ 由积分判别法发散；
- 3-2：$0<x<2$ 时绝对收敛；$x=0$ 时条件收敛；
  $x=2$ 时发散。

形式化约定：
- `term3` 见 `defs.lean`；
- 3-1 用 `SummationFilter.conditional ℕ` 表示按自然顺序部分和收敛，
  断言收敛当且仅当 $0\le x<2$；
- 3-2 分别断言 $0<x<2$ 时绝对值级数可和、$x=0$ 时绝对值级数不可和
  但原级数（条件）收敛、$x=2$ 时原级数不收敛。
-/

/-- 第 3-1 题：幂级数 $\sum_{n\ge1}\frac{\ln n}{n}(x-1)^n$
的收敛区间为 $[0,2)$。 -/
abbrev p3_1_stmt : Prop :=
  ∀ x : ℝ,
    Summable (fun n : ℕ => term3 x n) (SummationFilter.conditional ℕ) ↔
      0 ≤ x ∧ x < 2

/-- 第 3-2 题：$0<x<2$ 时绝对收敛；$x=0$ 时条件收敛；$x=2$ 时发散。 -/
abbrev p3_2_stmt : Prop :=
  (∀ x : ℝ, 0 < x → x < 2 → Summable (fun n : ℕ => |term3 x n|)) ∧
    ¬ Summable (fun n : ℕ => |term3 0 n|) ∧
    Summable (fun n : ℕ => term3 0 n) (SummationFilter.conditional ℕ) ∧
    ¬ Summable (fun n : ℕ => term3 2 n) (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.midterm.y2023_spring.p3
