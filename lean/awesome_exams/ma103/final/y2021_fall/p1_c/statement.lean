module

public import awesome_exams.ma103.final.y2021_fall.p1_c.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_c

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 1-c 题

题面：任意首项系数为 `(-1)^n` 的 `n` 次多项式都是某个线性算子的特征多项式。

判断：真。按试卷约定特征多项式为 `det(T - t I)`，其首项系数为 `(-1)^n`；反之，
对任意域 `K` 上首项系数为 `(-1)^n` 的 `n` 次多项式 `p`，`q = (-1)^n p` 为首一 `n` 次多项式，
取以 `q` 为特征多项式的友矩阵算子 `T : End K (Fin n → K)`，即有 `examCharpoly T = p`。
-/

/-- 第 1-c 题：对任意域 `K`，任意 `n` 次、首项系数为 `(-1)^n` 的多项式都是某个线性算子的
特征多项式（试卷符号约定 `det(T - t I)`）。 -/
abbrev p1_c_stmt : Prop :=
  ∀ {K : Type*} [Field K] (n : ℕ) (p : Polynomial K),
    p.natDegree = n → p.leadingCoeff = (-1 : K) ^ n →
      ∃ T : Module.End K (Fin n → K), examCharpoly T = p

end

end awesome_exams.ma103.final.y2021_fall.p1_c
