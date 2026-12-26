module

public import awesome_exams.ma101a.final.y2021_fall.p4.defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p4

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 4 题

原题面：设函数 $f(x)=(x^2+1)^{\ln x}$，$g(x)=\sin(x^2)$，计算 $f'(x)$ 和 $g^{(50)}(0)$。

形式化约定：
- 对 $x>0$，$f'(x)$ 由 `HasDerivAt` 断言：
  $$f'(x)=(x^2+1)^{\ln x}\left(\frac{2x\ln x}{x^2+1}+\frac{\ln(x^2+1)}{x}\right).$$
- $g^{(50)}(0)$ 用 `iteratedDeriv 50 g4 0` 表示；结论为
  $$g^{(50)}(0)=\frac{50!}{25!}.$$
  注意 $g(x)=\sin(x^2)=\sum_{k\ge0}\frac{(-1)^k x^{4k+2}}{(2k+1)!}$，
  因此 $50$ 阶导数在 $0$ 处的值是 $50!\cdot\frac{1}{25!}$；
  形式化解答中通过 $g$ 满足的常微分方程
  $$x g''(x)-g'(x)+4x^3g(x)=0$$
  递推验证，而对模 4 余 2 的偶数阶导数有
  $g^{(4k+2)}(0)=(-1)^k\frac{(4k+2)!}{(2k+1)!}$（$g^{(4k)}(0)=0$）。
- `p4_stmt` 为两个结论的合取。
-/

/-- 第 4 题：$f'(x)$ 的表达式以及 $g^{(50)}(0)=50!/25!$。 -/
abbrev p4_stmt : Prop :=
  (∀ x : ℝ, 0 < x →
    HasDerivAt f4
      (Real.rpow (x ^ 2 + 1) (Real.log x) *
        (2 * x * Real.log x / (x ^ 2 + 1) + Real.log (x ^ 2 + 1) / x)) x) ∧
  iteratedDeriv 50 g4 0 =
    ((Nat.factorial 50 : ℕ) : ℝ) / ((Nat.factorial 25 : ℕ) : ℝ)

end

end awesome_exams.ma101a.final.y2021_fall.p4
