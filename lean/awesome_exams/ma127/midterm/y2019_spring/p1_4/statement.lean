module

public import awesome_exams.ma127.midterm.y2019_spring.p1_4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_4

@[expose] public section

/-!
# MA127 2019 春 期中 判断题 1-4

原题面：若向量函数 $r(t)$ 恒与其导数 $\dfrac{dr}{dt}$ 垂直，
则 $|r(t)|$ 必为常数。

答案：**对**。由 $r(t)\cdot r'(t)=0$ 得
$(|r(t)|^2)'=2\,r(t)\cdot r'(t)=0$，故 $|r(t)|^2$ 为常数
（对可导函数在连通区间上导数为零即为常数）。

形式化约定：
- 向量取值类型为 `Fin 3 → ℝ`，内积与长度平方见 `defs.lean`；
- 可导性用 `∀ t, DifferentiableAt ℝ r t`，垂直条件用
  `dot3 (r t) (deriv r t) = 0`；
- 结论用长度平方 `normSq3 (r t)` 为常数表述，等价于 $|r(t)|$ 为常数。
-/

/-- 第 1-4 题（判断为真）：$r$ 可导且恒与导数垂直，则其长度平方为常数。 -/
abbrev p1_4_stmt : Prop :=
  ∀ r : ℝ → Fin 3 → ℝ,
    (∀ t : ℝ, DifferentiableAt ℝ r t) →
    (∀ t : ℝ, dot3 (r t) (deriv r t) = 0) →
    ∃ c : ℝ, ∀ t : ℝ, normSq3 (r t) = c

end

end awesome_exams.ma127.midterm.y2019_spring.p1_4
