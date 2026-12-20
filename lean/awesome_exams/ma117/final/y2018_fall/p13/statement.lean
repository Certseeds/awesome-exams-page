module

public import awesome_exams.ma117.final.y2018_fall.p13.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p13

open Filter MeasureTheory
open scoped Topology Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第十三题（反常积分参数与求值）

原题面：For what value of $a$ does
$$\int_1^{+\infty}\left(\frac{ax}{x^2+1}-\frac{1}{2x}\right)\,dx$$
converge? Evaluate the corresponding integral.

计算：当 $x\to+\infty$ 时
$$\frac{ax}{x^2+1}-\frac1{2x}
  =\frac{a-\frac12}{x}+O(x^{-3}).$$
因此部分积分为
$$\int_1^r\left(\frac{ax}{x^2+1}-\frac{1}{2x}\right)dx
  =\frac a2\ln(r^2+1)-\frac a2\ln2-\frac12\ln r
  =\left(a-\frac12\right)\ln r+O(1).$$
当 $r\to+\infty$ 时该式有有限极限当且仅当 $a-\frac12=0$，即
$$a=\frac12.$$
当 $a=\frac12$ 时，
$$\int_1^r\left(\frac{x}{2(x^2+1)}-\frac{1}{2x}\right)dx
  =\frac12\left[\frac12\ln(x^2+1)-\ln x\right]_1^r
  =\frac12\left[\ln\frac{\sqrt{x^2+1}}{x}\right]_1^r.$$
当 $r\to+\infty$ 时 $\ln\frac{\sqrt{r^2+1}}{r}\to0$；在 $x=1$ 处值为
$\frac12\ln\sqrt2$。故对应积分的值为
$$-\frac12\cdot\frac12\ln2=-\frac14\ln2.$$

形式化约定：

- 被积函数与收敛谓词定义在 `defs.lean` 中；
- 命题第一部分断言：对一切实数 $a$，
  `ImproperConvergesAtTop (integrand a) 1 ↔ a = 1 / 2`；
- 命题第二部分断言 $a=1/2$ 时部分积分当 $r\to+\infty$ 的极限为
  $-\dfrac{\ln2}{4}$，即 `Tendsto ... atTop (𝓝 (-(Real.log 2) / 4))`。
-/

/-- 第 13 题：反常积分收敛当且仅当 $a=1/2$，且此时积分值为
$-\dfrac{\ln2}{4}$。 -/
abbrev p13_stmt : Prop :=
  (∀ a : ℝ, ImproperConvergesAtTop (integrand a) 1 ↔ a = 1 / 2) ∧
  Tendsto (fun r : ℝ => ∫ x in (1 : ℝ)..r, integrand (1 / 2) x)
    atTop (𝓝 (-(Real.log 2) / 4))

end

end awesome_exams.ma117.final.y2018_fall.p13
