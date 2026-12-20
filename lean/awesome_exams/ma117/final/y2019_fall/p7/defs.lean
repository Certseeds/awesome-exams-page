module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p7

open scoped Topology

@[expose] public section

/-!
# MA117 2019 秋 期末 第 7 题

题面：点 $P(a,b)$ 在曲线 $l:(y-x)^3=y+x$ 上，且 $l$ 在 $P(a,b)$ 处的
切线斜率为 $3$，求 $a,b$。

计算：记 $F(x,y)=(y-x)^3-y-x$。
- 若存在 $a$ 邻域内的隐函数分支 $y(x)$ 满足 $y(a)=b$、$(y(x)-x)^3=y(x)+x$
  且 $y'(a)=3$，则对 $(y(x)-x)^3-(y(x)+x)\equiv 0$ 在 $a$ 处求导得
  $3(b-a)^2(3-1)=3+1$，即 $(b-a)^2=2/3$；
- 设 $d=b-a=\pm\sqrt{2/3}=\pm\sqrt6/3$，由 $(b-a)^3=b+a$ 得
  $a=(d^3-d)/2=-d/6$，$b=a+d=5d/6$，得到两组解
  $(a,b)=(-\sqrt6/18,\,5\sqrt6/18)$ 与
  $(a,b)=(\sqrt6/18,\,-5\sqrt6/18)$；
- 反之，记 $h(u)=(u^3-u)/2$，在 $u_0=\pm\sqrt6/3$ 处有 $h(u_0)=a$ 且
  $h'(u_0)=(3u_0^2-1)/2=1/2\ne0$，由反函数定理得到局部逆 $u(x)$，
  令 $y(x)=x+u(x)$ 即给出满足曲线方程且在 $a$ 处导数为 $1+2=3$ 的局部切线分支。

形式化约定：
- `onCurve x y` 表示 $(y-x)^3=y+x$；
- `HasTangentSlopeAt a b m` 表示存在局部曲线分支 $y:\mathbb{R}\to\mathbb{R}$
  过点 $(a,b)$、在 $a$ 的邻域上满足 `onCurve x (y x)` 且 `HasDerivAt y m a`；
- 结论写为 `HasTangentSlopeAt a b 3` 与两组精确解集合的等价。
-/

/-- 点 $(x,y)$ 在曲线 $(y-x)^3=y+x$ 上。 -/
def onCurve (x y : ℝ) : Prop :=
  (y - x) ^ 3 = y + x

/-- 曲线在点 $(a,b)$ 处存在斜率为 $m$ 的局部切线分支。 -/
def HasTangentSlopeAt (a b m : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, y a = b ∧ (∀ᶠ x in 𝓝 a, onCurve x (y x)) ∧ HasDerivAt y m a

end

end awesome_exams.ma117.final.y2019_fall.p7
