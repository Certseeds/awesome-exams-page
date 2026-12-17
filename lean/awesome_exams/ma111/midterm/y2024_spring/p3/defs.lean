module

public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p3

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 3 题：定义

题面：设 $k$ 为域，$f = x^{4} + x^{3} + x^{2} + x + 1 \in k[x]$，$R = k[x]/(f)$。
对 $g \in \{1, x, x^{2}, x^{3}\}$，判断 $f$ 与 $g$ 是否在 $k[x]$ 中互素；
若互素，在 $R$ 中计算 $g^{-1}$。

本文件抽取题面给定的多项式 $f$：
- `polyF K`：域 `K` 上的多项式 $x^{4}+x^{3}+x^{2}+x+1$。

商环 $R = k[x]/(f)$ 直接使用 Mathlib 的 `AdjoinRoot (polyF K)`（其底层即
`Polynomial K ⧸ Ideal.span {polyF K}`），也就是在 $k[x]$ 中添加 $f$ 的一个根所得的商环，
故 $R \cong k[x]/(f)$。
-/

/-- 第 3 题给定的多项式 $f = x^{4} + x^{3} + x^{2} + x + 1 \in k[x]$，
其中 `K` 为任意域。 -/
noncomputable def polyF (K : Type*) [Field K] : Polynomial K :=
  Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1

end

end awesome_exams.ma111.midterm.y2024_spring.p3
