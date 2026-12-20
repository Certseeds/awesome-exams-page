module

public import awesome_exams.ma117.final.y2023_fall.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_2

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-2

原题面：若函数 $f(x)=\ln x-\dfrac{x}{e}+C$，这里 $c>0$，则方程
$f(x)=0$ 的实根的数目是
(A) $3$；(B) $2$；(C) $1$；(D) $0$。

正确选项为 **(B)**，实根数目为 $2$。

计算：定义域为 $x>0$，
$$f'(x)=\frac1x-\frac1e,\qquad f''(x)=-\frac1{x^2}<0.$$
故 $f$ 在 $(0,e)$ 上严格递增、在 $(e,+\infty)$ 上严格递减，在 $x=e$ 取得
最大值
$$f(e)=\ln e-\frac ee+C=1-1+C=C>0.$$
又
$$\lim_{x\to0^+}f(x)=-\infty,\qquad
\lim_{x\to+\infty}f(x)=-\infty$$
（后一极限中 $-x/e$ 起主导作用）。因此由介值定理与严格单调性，
$f$ 在 $(0,e)$ 与 $(e,+\infty)$ 内各恰有一个零点，共 $2$ 个实根。

形式化约定：
- 函数 $f$ 定义在 `defs.lean` 的 `f1_2 C` 中，其中 $e=\mathrm{exp}(1)$；
- 题面公式中参数写作大写 $C$，随后条件写作小写 $c>0$，这里统一为同一个
  正实数参数 $C$；
- “实根的数目是 $2$”编码为：对任意 $C>0$，存在两个不同的正根，且所有正根
  恰为这两个（由于 $\ln x$ 的自然定义域为正实数，不在 $x>0$ 范围内的
  实数不算作方程的根）。
-/

/-- 第 1-2 题（正确选项 B）：对任意 $C>0$，方程
$\ln x-\dfrac{x}{e}+C=0$ 恰有两个正实根。 -/
abbrev p1_2_stmt : Prop :=
  ∀ C : ℝ, 0 < C →
    ∃ x₁ x₂ : ℝ,
      0 < x₁ ∧ x₁ < x₂ ∧
      f1_2 C x₁ = 0 ∧ f1_2 C x₂ = 0 ∧
      ∀ x : ℝ, 0 < x → f1_2 C x = 0 → x = x₁ ∨ x = x₂

end

end awesome_exams.ma117.final.y2023_fall.p1_2
