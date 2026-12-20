module

public import awesome_exams.ma117.final.y2023_fall.p2_5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_5

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-5

原题面：若
$$f(x)=\int_{\frac{\pi}{2}}^{x}e^{\sin t}\,dt,$$
则 $(f^{-1})'(0)=\underline{\quad\quad\quad}$。

答案：$\dfrac1e$。

计算：$f(\pi/2)=0$。由微积分基本定理，
$f'(x)=e^{\sin x}>0$ 对一切 $x$ 成立，故 $f$ 严格递增；且
$e^{\sin t}$ 为正的 $2\pi$ 周期函数，每个周期上的积分
$\int_0^{2\pi}e^{\sin t}\,dt>0$，所以
$\lim_{x\to+\infty}f(x)=+\infty$、
$\lim_{x\to-\infty}f(x)=-\infty$，从而 $f$ 是 $\mathbb R$ 到 $\mathbb R$
的双射，存在全局反函数 $f^{-1}$。由反函数求导公式，
$$(f^{-1})'(0)=\frac1{f'(f^{-1}(0))}
  =\frac1{f'(\pi/2)}
  =\frac1{e^{\sin(\pi/2)}}
  =\frac1e.$$

形式化约定：
- 函数 $f$ 定义在 `defs.lean` 的 `f2_5` 中；
- 命题同时断言：
  1. 对所有 $x$，`HasDerivAt f2_5 (exp (sin x)) x`；
  2. `f2_5 (π/2) = 0`；
  3. `Function.Bijective f2_5`（保证全局反函数存在）；
  4. `HasDerivAt (Function.invFun f2_5) (1 / exp 1) 0`，
     即反函数在 $0$ 处的导数为 $1/e$。
-/

/-- 第 2-5 题：$f(x)=\int_{\pi/2}^x e^{\sin t}\,dt$ 是 $\mathbb R$ 上的
双射，且其反函数在 $0$ 处的导数为 $1/e$。 -/
abbrev p2_5_stmt : Prop :=
  (∀ x : ℝ, HasDerivAt f2_5 (Real.exp (Real.sin x)) x) ∧
    f2_5 (Real.pi / 2) = 0 ∧
    Function.Bijective f2_5 ∧
    HasDerivAt (Function.invFun f2_5) (1 / Real.exp 1) 0

end

end awesome_exams.ma117.final.y2023_fall.p2_5
