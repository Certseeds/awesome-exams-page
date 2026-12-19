module
public import awesome_exams.ma101a.final.y2020_fall.p8.defs


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p8

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 8 题（解答题）

原题面：定义在 $\mathbb{R}$ 上的函数 $f$ 恒正、可导，
$f(0)=1$，$|f'(x)|\le 1/f(x)$，求 $f(2020)$ 可能取到的最大值。

命题 `p8_stmt` 同时陈述两部分：
1. 对一切满足条件的 $f$，有 $f(2020)\le\sqrt{4041}$；
2. 存在满足条件的 $f$ 使等号成立（即最大值可以取到）。

等号情形由分段函数
$f(x)=e^x$（$x\le0$），$f(x)=\sqrt{1+2x}$（$x>0$）
达到：在 $x\ge0$ 上 $f f'=1$ 取等号。
-/

/-- 第 8 题：$f(2020)$ 的最大可取值是 $\sqrt{4041}$（上界加可达性）。 -/
abbrev p8_stmt : Prop :=
  (∀ f : ℝ → ℝ, Admissible f → f 2020 ≤ Real.sqrt 4041) ∧
    (∃ f : ℝ → ℝ, Admissible f ∧ f 2020 = Real.sqrt 4041)

end

end awesome_exams.ma101a.final.y2020_fall.p8
