module

public import awesome_exams.ma111.midterm.y2020_spring.p7.defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p7

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 7 题（证明题）

题面：设 $N \in M_{n}(K)$ 为幂零矩阵，$f \in K[X]$，$A = f(N)$。
证明：$A$ 是幂零矩阵当且仅当多项式 $f$ 的常数项为 $0$。

形式化采用如下量词顺序：域 `K` → 正整数 `n`（显式假设 `0 < n`）→ 矩阵 `N` →
前提 `IsNilpotentMatrix N` → 多项式 `f` → 结论。其中 $f(N)$ 用矩阵代数中的多项式求值
`Polynomial.aeval N f` 表示，`f.coeff 0` 即 $f$ 的常数项。`0 < n` 不可省去：若 `n = 0`，
矩阵环 `Matrix (Fin 0) (Fin 0) K` 平凡（`1 = 0`），此时任意矩阵都幂零，等价式失效。
-/

/-- 第 7 题：对任意域 `K`、正整数阶数 `n`、幂零矩阵 `N` 与多项式 `f`，矩阵
`f(N) = Polynomial.aeval N f` 幂零当且仅当 `f` 的常数项 `f.coeff 0` 为 `0`。 -/
abbrev p7_stmt : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ), 0 < n → ∀ (N : Matrix (Fin n) (Fin n) K),
    IsNilpotentMatrix N → ∀ (f : Polynomial K),
      IsNilpotentMatrix (Polynomial.aeval N f) ↔ f.coeff 0 = 0

end

end awesome_exams.ma111.midterm.y2020_spring.p7
