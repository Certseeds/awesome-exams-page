module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_4

@[expose] public section

/-- 参数 `a, b` 对应的集合 `V(a, b) ⊆ ℝ⁴`：向量 `p` 的四个坐标依次为
`x = p 0, y = p 1, z = p 2, w = p 3`，满足题中两个线性方程。 -/
def Vset (a b : ℝ) : Set (Fin 4 → ℝ) :=
  {p | p 0 + 2 * p 1 + 3 * p 2 + 4 * p 3 = a + b + 1 ∧
       p 0 - 2 * p 1 + 4 * p 2 - p 3 = a - 2 * b - 5}

end

end awesome_exams.ma103.midterm.y2022_fall.p1_4
