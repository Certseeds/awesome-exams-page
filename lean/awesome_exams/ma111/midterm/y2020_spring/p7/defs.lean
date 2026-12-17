module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p7

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 7 题：定义

本题涉及域 $K$ 上的 $n$ 阶矩阵 $N \in M_n(K)$、$N$ 的幂零性，以及多项式 $f \in K[X]$ 在矩阵
代数中的取值 $f(N)$。

- `IsNilpotentMatrix N`：矩阵 `N` 是幂零矩阵，即存在正整数 `k` 使得 `N ^ k = 0`。
  这里要求 `0 < k`：对非零阶矩阵（`0 < n`）这与通常的幂零定义一致（`k = 0` 时
  `N ^ 0 = 1 ≠ 0` 不可能是 `0`）；对 `n = 0` 的退化情形，`0 < k` 排除了用 `k = 0`
  把任意矩阵都判为幂零的平凡化，与题面“幂零矩阵”的本意相符。
- $f(N)$：把 $N$ 视为 $K$-代数 `Matrix (Fin n) (Fin n) K` 的元素，用
  `Polynomial.aeval N f` 求值，其类型为 `Matrix (Fin n) (Fin n) K`。
- 常数项：`f.coeff 0`。

本题命题 `p7_stmt` 声明在 `statement.lean` 中，且显式要求 `0 < n`：若 `n = 0`，则矩阵环
`Matrix (Fin 0) (Fin 0) K` 是平凡环（`1 = 0`），任意矩阵都幂零，等价式不再成立。
-/

/-- 域 `K` 上的 `n` 阶矩阵 `N` 是幂零矩阵：存在正整数 `k` 使得 `N ^ k = 0`。 -/
def IsNilpotentMatrix {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ k : ℕ, 0 < k ∧ N ^ k = 0

end

end awesome_exams.ma111.midterm.y2020_spring.p7
