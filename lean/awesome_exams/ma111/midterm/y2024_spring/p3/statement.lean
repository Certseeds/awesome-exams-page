module

public import awesome_exams.ma111.midterm.y2024_spring.p3.defs
public import Mathlib.RingTheory.AdjoinRoot

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p3

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 3 题

题面：设 $k$ 为域，$f = x^{4} + x^{3} + x^{2} + x + 1 \in k[x]$，$R = k[x]/(f)$。
对 $g \in \{1, x, x^{2}, x^{3}\}$ 分别回答：
- 3-1：判断 $f$ 与 $g$ 是否在 $k[x]$ 中互素；
- 3-2：若互素，在 $R$ 中计算 $g^{-1}$。

参考答案：四者 $g = 1, x, x^{2}, x^{3}$ 均与 $f$ 在 $k[x]$ 中互素
（$x$ 与 $f$ 互素：$f(0) = 1$，故 $x \nmid f$，而 $x$ 不可约；从而 $x^{i}$ 也与 $f$ 互素）。
在 $R = k[x]/(f)$ 中（$R$ 用 `AdjoinRoot (polyF K)` 表示，$\bar{g}$ 表示 $g$ 的等价类）：
$1^{-1} = 1$，$x^{-1} = -(x^{3} + x^{2} + x + 1)$（因 $x \cdot (-(x^{3}+x^{2}+x+1)) = 1 - f \equiv 1$），
$(x^{2})^{-1} = x^{3}$，$(x^{3})^{-1} = x^{2}$（因 $x^{5} \equiv 1 \pmod f$，$x^{5} - 1 = (x - 1) f$）。
上述结论对任意域 $k$ 成立，包括 $\operatorname{char} k = 2$ 与 $\operatorname{char} k = 5$。

本文件将 3-1、3-2 的两个结论分别形式化为 `p3_1_stmt` 与 `p3_2_stmt`：
- `p3_1_stmt`：对任意域 $K$ 与任意 $i \le 3$，$f$ 与 $x^{i}$ 在 $K[x]$ 中互素；
  这里 $i = 0, 1, 2, 3$ 依次对应 $g = 1, x, x^{2}, x^{3}$（$x^{0} = 1$）。
- `p3_2_stmt`：在商环 $R = k[x]/(f) \cong$ `AdjoinRoot (polyF K)` 中，四个 $g$ 的指定逆元
  与 $g$ 的乘积均为 $1$。
-/

/-- 第 3 题 (3-1)：对任意域 $K$，多项式 $f = x^{4} + x^{3} + x^{2} + x + 1$ 与
$x^{i}$（$i = 0, 1, 2, 3$，依次对应 $g = 1, x, x^{2}, x^{3}$）在 $K[x]$ 中均互素。 -/
abbrev p3_1_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K], ∀ i : ℕ, i ≤ 3 → IsCoprime (polyF K) (Polynomial.X ^ i)

/-- 第 3 题 (3-2)：在商环 $R = k[x]/(f) \cong$ `AdjoinRoot (polyF K)` 中，对任意域 $K$
（含 $\operatorname{char} K = 2$ 与 $\operatorname{char} K = 5$），四个指定逆元分别满足
$1 \cdot 1 = 1$，$x \cdot -(x^{3}+x^{2}+x+1) = 1$，$(x^{2}) \cdot x^{3} = 1$，
$(x^{3}) \cdot x^{2} = 1$；即 $1^{-1} = 1$，$x^{-1} = -(x^{3}+x^{2}+x+1)$，
$(x^{2})^{-1} = x^{3}$，$(x^{3})^{-1} = x^{2}$。 -/
abbrev p3_2_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    AdjoinRoot.mk (polyF K) (1 : Polynomial K) *
        AdjoinRoot.mk (polyF K) (1 : Polynomial K) = 1 ∧
      AdjoinRoot.mk (polyF K) Polynomial.X *
          AdjoinRoot.mk (polyF K)
            (-(Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)) = 1 ∧
      AdjoinRoot.mk (polyF K) (Polynomial.X ^ 2) *
          AdjoinRoot.mk (polyF K) (Polynomial.X ^ 3) = 1 ∧
      AdjoinRoot.mk (polyF K) (Polynomial.X ^ 3) *
          AdjoinRoot.mk (polyF K) (Polynomial.X ^ 2) = 1

end

end awesome_exams.ma111.midterm.y2024_spring.p3
