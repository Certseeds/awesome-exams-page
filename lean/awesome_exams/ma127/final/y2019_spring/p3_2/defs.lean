module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p3_2

@[expose] public section

/-!
# MA127 2019 春 期末 填空题 3-2 的给定对象

题面函数
$$f(x,y)=x^2+xy+y^2-y,\qquad \text{求在 }(-1,2)\text{ 处增长最快的方向}.$$
-/

/-- 第 3-2 题的函数 $f(x,y)=x^2+xy+y^2-y$。 -/
def f3_2 (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 - p.2

/-- 单位向量 `u` 是函数 `f` 在点 `p` 处增长最快的方向：`u` 为单位向量，
且对一切单位向量 `v`，方向导数 `Df(p) v` 不超过 `Df(p) u`。 -/
def MaxIncreaseDirection (f : ℝ × ℝ → ℝ) (p u : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ f p ∧
    u.1 ^ 2 + u.2 ^ 2 = 1 ∧
    ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 = 1 →
      fderiv ℝ f p v ≤ fderiv ℝ f p u

end

end awesome_exams.ma127.final.y2019_spring.p3_2
