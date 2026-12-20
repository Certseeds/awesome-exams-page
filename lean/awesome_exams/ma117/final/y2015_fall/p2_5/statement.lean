module

public import awesome_exams.ma117.final.y2015_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_5

@[expose] public section

/-!
# MA117 2015 秋 期末 填空题 2-5

原题面：函数 $f(x)=\ln(1+x^2)$ 在区间 $[-1,2]$ 的最大值是
$\underline{\quad\quad\quad}$，最小值是 $\underline{\quad\quad\quad}$。

答案：最大值 $\ln 5$，最小值 $0$。

计算：$f'(x)=\dfrac{2x}{1+x^2}$，唯一驻点为 $x=0$。比较
$$f(-1)=\ln 2,\qquad f(0)=0,\qquad f(2)=\ln 5,$$
其中 $\ln 5$ 最大、$0$ 最小。又 $f$ 在 $[-1,0]$ 递减、在 $[0,2]$ 递增，
故最大值为 $\ln 5$（在 $x=2$ 取到），最小值为 $0$（在 $x=0$ 取到）。

形式化约定：
- 函数定义在 `defs.lean` 的 `fun25`；
- 命题断言对一切 $x\in[-1,2]$ 有 $f(x)\le\ln 5$ 与 $0\le f(x)$，
  并分别在 $x=2$ 与 $x=0$ 取到等号（从而确为最大值与最小值）。
-/

/-- 第 2-5 题：$f(x)=\ln(1+x^2)$ 在 $[-1,2]$ 上的最大值为 $\ln 5$
（在 $x=2$ 取到），最小值为 $0$（在 $x=0$ 取到）。 -/
abbrev p2_5_stmt : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 2, fun25 x ≤ Real.log 5) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 2, 0 ≤ fun25 x) ∧
    fun25 2 = Real.log 5 ∧
    fun25 0 = 0

end

end awesome_exams.ma117.final.y2015_fall.p2_5
