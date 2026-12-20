module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p6

@[expose] public section

/-!
# MA117 2022 秋 期末 第 6 题（计算题）的给定对象

原题面：计算下列极限：
- 6-1：$\displaystyle\lim_{x\to0^+}\frac{\ln\tan 7x}{\ln\tan 2x}$；
- 6-2：$\displaystyle\lim_{n\to\infty}\sum_{k=1}^n\frac{k}{n^2}
  \sin^2\left(1+\frac{k}{n}\right)$。

6-1 计算：$x\to0^+$ 时 $\tan7x\sim7x$、$\tan2x\sim2x$，故
$$\frac{\ln\tan7x}{\ln\tan2x}
  =\frac{\ln7+\ln x+o(1)}{\ln2+\ln x+o(1)}\to1.$$
（用洛必达法则同样得极限 $1$。）

6-2 计算：原式为 $g(x)=x\sin^2(1+x)$ 在 $[0,1]$ 上的右端点黎曼和
$$\frac1n\sum_{k=1}^n\frac{k}{n}\sin^2\left(1+\frac{k}{n}\right)
  \xrightarrow{n\to\infty}\int_0^1 x\sin^2(1+x)\,dx.$$
由 $\sin^2(1+x)=\frac{1-\cos(2+2x)}2$，
$$\int_0^1 x\sin^2(1+x)\,dx
  =\frac14-\frac12\int_0^1 x\cos(2+2x)\,dx,$$
而
$$\int_0^1 x\cos(2+2x)\,dx
  =\left[\frac x2\sin(2+2x)+\frac14\cos(2+2x)\right]_0^1
  =\frac12\sin4+\frac14(\cos4-\cos2).$$
故极限为
$$\frac14-\frac14\sin4-\frac18\cos4+\frac18\cos2.$$

这里把和式极限编码为其精确闭式（实数弧度制下的 $\sin 4,\cos4,\cos2$）。
-/

/-- 第 6-1 题的函数 $\dfrac{\ln\tan7x}{\ln\tan2x}$。 -/
noncomputable def ratio6_1 (x : ℝ) : ℝ :=
  Real.log (Real.tan (7 * x)) / Real.log (Real.tan (2 * x))

/-- 第 6-2 题的和式
$\sum_{k=1}^n\dfrac{k}{n^2}\sin^2\left(1+\dfrac{k}{n}\right)$。 -/
noncomputable def sum6_2 (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (k : ℝ) / (n : ℝ) ^ 2 *
      (Real.sin (1 + (k : ℝ) / (n : ℝ))) ^ 2

end

end awesome_exams.ma117.final.y2022_fall.p6
