module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_4

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-4 的给定对象

题面讨论级数
$$\sum_{n=1}^{\infty}\left(\frac{\sin(an)}{n^2}+\frac{(-1)^n}{n+1}\right),$$
其中 $a$ 为常数。这里用 `SummationFilter.conditional ℕ` 表示通常的部分和收敛，
用绝对值级数不收敛表示“非绝对收敛”。
-/

/-- 第 `n + 1` 项（对应原级数下标 $n+1$）。 -/
noncomputable def seriesTerm (a : ℝ) (n : ℕ) : ℝ :=
  Real.sin (a * (n + 1 : ℝ)) / (n + 1 : ℝ) ^ 2 +
    (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) + 1)

/-- 实级数条件收敛：本身按部分和收敛，但绝对值级数不收敛。 -/
noncomputable def ConvergesConditionally (f : ℕ → ℝ) : Prop :=
  Summable f (SummationFilter.conditional ℕ) ∧
    ¬ Summable (fun n : ℕ => |f n|) (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.final.y2022_spring.p1_4
