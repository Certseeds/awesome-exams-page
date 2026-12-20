module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-5

原题面：函数 $f(x)$ 满足
$$
x f''(x)+3x\bigl(f'(x)\bigr)^2=e^{-x}-1,\qquad \forall x\in(-\infty,+\infty),
$$
且有 $f'(x_0)=0$（$x_0\ne0$）。下列叙述中哪一个一定是正确：
(A) $f$ 在 $x_0$ 处取到局部极大值；
(B) $f$ 在 $x_0$ 处取到局部极小值；
(C) $(x_0,f(x_0))$ 是一个拐点；
(D) 上述 (A)、(B) 和 (C) 都不对。

正确选项为 **(A)**。

局部推理：在 $x_0\ne0$ 处，若 $f$ 在 $x_0$ 二阶可导且方程在该点成立，
则
$$x_0 f''(x_0)+3x_0\bigl(f'(x_0)\bigr)^2=e^{-x_0}-1.$$
由 $f'(x_0)=0$ 得 $x_0 f''(x_0)=e^{-x_0}-1$，即
$$f''(x_0)=\frac{e^{-x_0}-1}{x_0}<0,$$
因为对任意 $t\ne0$ 有 $\dfrac{e^t-1}{t}>0$，取 $t=-x_0$。
于是 $f'(x_0)=0$ 且 $f''(x_0)<0$：$f'$ 在 $x_0$ 左侧为正、右侧为负，
故 $f$ 在 $x_0$ 处取得局部极大值（事实上是严格局部极大值）。
因此 (A) 一定正确，(B)、(D) 不对；在原卷所写的全局方程口径下 $f''$ 连续且在 $x_0$
附近恒负，凹凸性不变号，故 $(x_0,f(x_0))$ 也不是拐点，(C) 不对（注意在下方点值
局部化形式化口径中仅能推出 $f''(x_0)<0$ 与局部极大值，不额外断言邻域内 $f''$ 恒负）。

关于原题面全局条件的说明（重要）：若要求
$x f''(x)+3x(f'(x))^2=e^{-x}-1$ 对所有 $x\in\mathbb R$ 成立且 $f$ 在
$\mathbb R$ 上二阶可导，则前提在数学上**不可满足**。事实上在 $x>0$ 上令
$u=f'$，则
$$u'(x)=\frac{e^{-x}-1}{x}-3u(x)^2,\qquad \frac{e^{-x}-1}{x}<0.$$
故 $u$ 严格递减；若某点 $u(x_1)\le0$，则在 $x\ge x_1$ 上 $u'\le -3u^2$，
导致 $u$ 在有限区间内爆破到 $-\infty$（令 $v=-u>0$，则 $v'\ge3v^2$）；
若 $u$ 始终为正，则对 $x\ge1$ 有 $u'(x)\le -(1-e^{-1})/x$，从而 $u$ 在
有限点穿过 $0$，继而同样爆破。这与 $f'$ 处处有限可导矛盾。因此不存在
满足全局方程的二阶可导函数 $f$；原题应理解为在 $x_0$ 处的局部条件
（或回忆版题面有误）。

形式化约定：
- 仅在 $x_0$ 处采用点值形式的方程假设，以保持命题非空真并忠实于原题的
  局部极值判别推理；
- 假设 `x₀ ≠ 0`，`f` 在 `x₀` 的某邻域内处处可导
  （`∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x`），`f'` 在 `x₀` 处可导且导数为
  `c`（`HasDerivAt (deriv f) c x₀`，即二阶导数 $f''(x_0)=c$ 存在），
  方程在 $x_0$ 处成立
  `x₀ * c + 3 * x₀ * (deriv f x₀)^2 = Real.exp (-x₀) - 1`，
  且 `deriv f x₀ = 0`；
- 结论为 `IsLocalMax f x₀`（对应选项 (A)）；
- 非空性验证：取 $x_0=1$，$c=e^{-1}-1<0$，
  $f(x)=\dfrac{c}{2}(x-1)^2$。则 $f$ 处处可导，`deriv f x = c(x-1)`，
  `deriv (deriv f) x = c`，$f'(1)=0$，且在 $x_0=1$ 处
  $1\cdot c+3\cdot1\cdot0=e^{-1}-1$，前提全部成立，且 $f$ 在 $x_0=1$ 处
  取得局部极大值。故命题非空真。
-/

/-- 第 1-5 题（正确选项 A，局部化口径）：若 $f$ 在 $x_0$ 的某邻域内可导，
$f'$ 在 $x_0$ 处可导且导数（二阶导数）为 $c$，在 $x_0$ 处
$x_0 c+3x_0(f'(x_0))^2=e^{-x_0}-1$ 成立，并且 $f'(x_0)=0$、$x_0\ne0$，
则 $f$ 在 $x_0$ 处取得局部极大值。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x₀ c : ℝ),
    x₀ ≠ 0 →
    (∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x) →
    HasDerivAt (deriv f) c x₀ →
    x₀ * c + 3 * x₀ * (deriv f x₀) ^ 2 = Real.exp (-x₀) - 1 →
    deriv f x₀ = 0 →
    IsLocalMax f x₀

end

end awesome_exams.ma117.final.y2023_fall.p1_5
