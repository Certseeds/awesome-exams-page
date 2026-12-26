module

public import awesome_exams.ma127.midterm.y2021_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p8

@[expose] public section

/-!
# MA127 2021 春 期中 第八题

原题面：判断级数
$\sum_{n=1}^{\infty}\frac{(-1)^{n+1}}{n^p(\ln n)^2}$（$p>0$）
绝对收敛、条件收敛还是发散，并说明理由。
（原题求和从 $n=2$ 起，以使 $\ln n$ 项有意义。）

答案：
- 当 $p\ge1$ 时绝对收敛：由积分判别法
  $\int_2^\infty \frac{dx}{x^p(\ln x)^2}\le
   \int_2^\infty\frac{dx}{x(\ln x)^2}=\frac1{\ln2}<\infty$；
- 当 $0<p<1$ 时条件收敛：$u_n=\frac1{n^p(\ln n)^2}>0$
  单调递减趋于 $0$，由 Leibniz 判别法交错级数收敛；
  而 $p<1$ 时 $\int_2^\infty\frac{dx}{x^p(\ln x)^2}$ 发散，
  故绝对值级数发散。

形式化约定：
- `term8` 见 `defs.lean`，下标平移后原求和起点 $n=2$ 对应 Lean 的 $n=0$；
- 绝对收敛用 `Summable (fun n => |term8 p n|)`；
- 条件收敛用
  `Summable (fun n => term8 p n) (SummationFilter.conditional ℕ)`
  与非绝对可和的合取；
- 命题分 $p\ge1$ 与 $0<p<1$ 两段断言题面结论。
-/

/-- 第 8 题：$p\ge1$ 时级数绝对收敛；$0<p<1$ 时级数条件收敛。 -/
abbrev p8_stmt : Prop :=
  (∀ p : ℝ, 1 ≤ p → Summable (fun n : ℕ => |term8 p n|)) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      Summable (fun n : ℕ => term8 p n) (SummationFilter.conditional ℕ) ∧
        ¬ Summable (fun n : ℕ => |term8 p n|))

end

end awesome_exams.ma127.midterm.y2021_spring.p8
