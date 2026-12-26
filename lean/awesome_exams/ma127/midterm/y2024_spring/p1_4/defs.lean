module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_4

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-4 的给定对象

原题面：级数
$$\sum_{n=1}^{\infty}\left(\frac{\sin^{p}n}{n^{2}}+\frac{(-1)^{n}}{n}\right),
\qquad p>0,$$
下列描述中一定正确的是
(A) 发散；(B) 条件收敛；(C) 绝对收敛；(D) 收敛性依赖 $p$。

答案：**(B) 条件收敛**。
- 第一项 $\sin^p n/n^2$ 的绝对值被 $1/n^2$ 控制，其绝对值级数收敛；
- 第二项 $\sum(-1)^n/n$ 由 Leibniz 判别法条件收敛；
- 和的绝对值级数发散：沿 $n$ 为偶数的项，
  $\left|\frac{\sin^pn}{n^2}+\frac{(-1)^n}{n}\right|
    \ge\frac1n-\frac1{n^2}$。

注：题面 $\sin^p n$ 在 $p$ 非整数且 $\sin n<0$ 时不是实数；
为使“一定收敛”的结论在所有 $p>0$ 下良定义，这里按
$|\sin n|^p$ 建模，其绝对值级数的收敛性与 $\sin^pn$ 的情形一致。

级数收敛按通常部分和极限语义 `SummationFilter.conditional ℕ` 表示，
绝对收敛为绝对值级数的无条件可和 `Summable`。
-/

/-- 第 1-4 题级数通项（指标平移后）
$a_{n+1}=\dfrac{|\sin(n+1)|^p}{(n+1)^2}+\dfrac{(-1)^{n+1}}{n+1}$。 -/
noncomputable def term14 (p : ℝ) (n : ℕ) : ℝ :=
  |Real.sin (((n + 1 : ℕ) : ℝ))| ^ p / (((n + 1 : ℕ) : ℝ) ^ 2) +
    (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)

/-- 级数 $\sum_{n\ge1} term14\,p\,(n-1)$ 按通常部分和意义收敛。 -/
noncomputable def series14 (p : ℝ) : Prop :=
  Summable (fun n : ℕ => term14 p n) (SummationFilter.conditional ℕ)

/-- 级数 $\sum_{n\ge1} |term14\,p\,(n-1)|$ 绝对收敛。 -/
noncomputable def absSeries14 (p : ℝ) : Prop :=
  Summable (fun n : ℕ => |term14 p n|)

end

end awesome_exams.ma127.midterm.y2024_spring.p1_4
