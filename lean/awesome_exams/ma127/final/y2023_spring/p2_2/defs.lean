module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_2

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-2 的给定对象

题面：若函数 $f(x)$ 的麦克劳林级数为
$$\sum_{n=1}^{\infty}\frac{x^{2n+2}}{n(n+4)2^{n}},$$
求 $f^{(6)}(0)$。

这里把该级数按 $x$ 的幂次写为 $\sum_{k\ge0} c_k x^k$：
仅当 $k=2m+2$（$m\ge1$ 为自然数，对应原下标 $n=m$）时
$c_k=\frac1{m(m+4)2^m}$，其余 $c_k=0$。
按麦克劳林级数的标准定义，其 $x^k$ 系数为
$f^{(k)}(0)/k!$，故 `HasMaclaurinSeries22 f` 表示
对所有 $k\ge0$ 有 $f^{(k)}(0)/k!=c_k$；
这一条件只要求各阶导数系数与给定级数一致，不要求 $f$ 在该级数收敛处解析展开。
-/

/-- 麦克劳林级数中 $x^k$ 的系数 $c_k$。 -/
noncomputable def maclaurinCoeff22 (k : ℕ) : ℝ :=
  if 4 ≤ k ∧ k % 2 = 0 then
    let j : ℕ := (k - 2) / 2
    (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 4) * (2 : ℝ) ^ j)
  else 0

/-- 函数 $f:\mathbb R\to\mathbb R$ 的麦克劳林级数系数恰为题给级数的系数：
对所有 $n$，$f^{(n)}(0)/n!=c_n$。 -/
def HasMaclaurinSeries22 (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, iteratedDeriv n f 0 / (Nat.factorial n : ℝ) = maclaurinCoeff22 n

end

end awesome_exams.ma127.final.y2023_spring.p2_2
