module

public import awesome_exams.ma117.final.y2018_fall.p8.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p8

@[expose] public section

/-!
# MA117 2018 秋 期末 第八题（求导数）

原题面：Find the derivative of the following functions:
- (1) $f(x)=\left(\dfrac{\sin x}{x}\right)^{x^2}$，$0<x<\dfrac{\pi}{2}$；
- (2) $f(x)=\left(\dfrac{(x+2)(x-1)}{(x-2)(x+3)}\right)^{5}$，$x>2$。

计算：

(1) 在 $0<x<\pi/2$ 上 $\sin x/x>0$，写
$f_1(x)=e^{x^2\ln(\sin x/x)}$。求导得
$$\ln f_1(x)=x^2\ln\frac{\sin x}{x},$$
$$\frac{f_1'(x)}{f_1(x)}
  =2x\ln\frac{\sin x}{x}+x^2\left(\frac{\cos x}{\sin x}-\frac1x\right),$$
故
$$f_1'(x)=\left(\frac{\sin x}{x}\right)^{x^2}
  \left(2x\ln\frac{\sin x}{x}
    +x^2\frac{\cos x}{\sin x}-x\right).$$

(2) 令 $g_2(x)=\dfrac{(x+2)(x-1)}{(x-2)(x+3)}
  =1+\dfrac{4}{x^2+x-6}=1+\dfrac4{(x-2)(x+3)}$（$x>2$），则
$g_2'(x)=-\dfrac{4(2x+1)}{(x^2+x-6)^2}$，于是
$$f_2'(x)=5g_2(x)^4g_2'(x)
  =-\frac{20(2x+1)}{(x^2+x-6)^2}
    \left(\frac{(x+2)(x-1)}{(x-2)(x+3)}\right)^4.$$

形式化约定：

- 函数 $f_1,g_2,f_2$ 定义在 `defs.lean` 中；
- 8(1) 在定义域 $0<x<\pi/2$ 上以 `HasDerivAt` 陈述导数公式；
- 8(2) 在定义域 $x>2$ 上以 `HasDerivAt` 陈述导数公式；
- 命题 `p8_stmt` 为两个小题结论的合取。
-/

/-- 8(1)：对 $0<x<\pi/2$，
$$\left(\left(\frac{\sin x}{x}\right)^{x^2}\right)'
  =\left(\frac{\sin x}{x}\right)^{x^2}
   \left(2x\ln\frac{\sin x}{x}+x^2\frac{\cos x}{\sin x}-x\right).$$ -/
abbrev p8_1_stmt : Prop :=
  ∀ x : ℝ, 0 < x → x < Real.pi / 2 →
    HasDerivAt f1
      (f1 x * (2 * x * Real.log (Real.sin x / x) +
        x ^ 2 * (Real.cos x / Real.sin x) - x)) x

/-- 8(2)：对 $x>2$，$f_2'(x)=-\dfrac{20(2x+1)}{(x^2+x-6)^2}g_2(x)^4$。 -/
abbrev p8_2_stmt : Prop :=
  ∀ x : ℝ, 2 < x →
    HasDerivAt f2
      (-(20 : ℝ) * (2 * x + 1) * g2 x ^ 4 / (x ^ 2 + x - 6) ^ 2) x

/-- 第八题：两小问的导数公式同时成立。 -/
abbrev p8_stmt : Prop :=
  p8_1_stmt ∧ p8_2_stmt

end

end awesome_exams.ma117.final.y2018_fall.p8
