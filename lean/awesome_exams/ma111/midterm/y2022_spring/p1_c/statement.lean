module

public import awesome_exams.ma111.midterm.y2022_spring.p1_c.defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_c

@[expose] public section

/-- 第 1 题 (1-C)（判断题，答案“对”）：设 `K` 为任意域，`V` 为任意有限维 `K`-向量空间，
`N : Module.End K V` 为 `V` 上的幂零线性变换（存在正整数 `k` 使 `N ^ k = 0`），且
`V` 非零（`0 < finrank K V`，排除零维退化情形）。则以下两个条件等价：
- `N` 是循环的（`IsCyclicEnd N`：存在 `v : V`，使 `{N ^ i v | i : ℕ}` 张成整个 `V`）；
- `N` 的 Jordan 标准形只包含一个 Jordan 块（`HasSingleJordanBlock N`），即 `N` 在某组基下的
  矩阵为单个 Jordan 块 `J_{n+1}(0)`（链基条件 `N (b 0) = 0` 且 `N (b (i + 1)) = b i`）。 -/
abbrev p1_c_stmt : Prop :=
  ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (N : Module.End K V), 0 < Module.finrank K V → IsNilpotentEnd N →
      (IsCyclicEnd N ↔ HasSingleJordanBlock N)

end

end awesome_exams.ma111.midterm.y2022_spring.p1_c
