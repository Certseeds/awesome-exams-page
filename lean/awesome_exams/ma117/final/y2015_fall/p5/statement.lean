module

public import awesome_exams.ma117.final.y2015_fall.p5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p5

@[expose] public section

/-!
# MA117 2015 秋 期末 第 5 题（计算题）

原题面：
$$\int\sqrt{\frac{6-x}{x-3}}\,dx.$$

计算：根号内非负且分母非零的实定义域为 $3<x\le6$。在 $(3,6)$ 上令
$y=\sqrt{\dfrac{6-x}{x-3}}$，则
$$x=\frac{6+3y^2}{1+y^2}=3+\frac{3}{1+y^2},\qquad
dx=-\frac{6y}{(1+y^2)^2}\,dy,$$
且 $\dfrac{3y}{1+y^2}=\sqrt{(6-x)(x-3)}$。于是
$$\int y\,dx
  =-6\int\frac{y^2}{(1+y^2)^2}\,dy
  =-3\arctan y+\frac{3y}{1+y^2}+C,$$
即原函数可取
$$F(x)=\sqrt{(6-x)(x-3)}-3\arctan\sqrt{\frac{6-x}{x-3}}.$$
直接求导可验证 $F'(x)=\sqrt{\dfrac{6-x}{x-3}}$ 对 $x\in(3,6)$ 成立。

形式化约定：
- 被积函数与原函数定义在 `defs.lean` 的 `integrand5`、`antideriv5`；
- 不定积分用验证原函数编码为 `HasDerivAt antideriv5 (integrand5 x) x`；
- 定义域取开区间 $(3,6)$：根号内为正、分母为正；不包含端点 $x=3$（无定义）
  与 $x=6$（避免端点处单侧导数处理）。任意常数 $C$ 省略。
-/

/-- 第 5 题：对一切 $x\in(3,6)$，
$\sqrt{(6-x)(x-3)}-3\arctan\sqrt{\dfrac{6-x}{x-3}}$ 是
$\sqrt{\dfrac{6-x}{x-3}}$ 的原函数，即
$$\left(\sqrt{(6-x)(x-3)}
  -3\arctan\sqrt{\frac{6-x}{x-3}}\right)'
  =\sqrt{\frac{6-x}{x-3}}.$$ -/
abbrev p5_stmt : Prop :=
  ∀ x : ℝ, 3 < x → x < 6 →
    HasDerivAt antideriv5 (integrand5 x) x

end

end awesome_exams.ma117.final.y2015_fall.p5
