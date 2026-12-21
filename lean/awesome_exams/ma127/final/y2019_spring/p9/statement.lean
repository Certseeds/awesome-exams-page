module

public import awesome_exams.ma127.final.y2019_spring.p9.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p9

@[expose] public section

/-!
# MA127 2019 春 期末 第 9 题

原题面：用二重积分换元法（换元自行寻找）计算
$$\iint_D e^{\frac{y-x}{y+x}}\,dx\,dy,$$
其中 $D$ 是由直线 $x=0$、$y=0$、$x+y=2$ 围成的三角形区域。

独立计算（与参考答案一致）：
令 $u=y-x,\ v=y+x$，则雅可比绝对值为 $1/2$，区域变为
$0\le v\le2,\ -v\le u\le v$。于是
$$\iint_D e^{\frac{y-x}{y+x}}\,dx\,dy
  =\int_0^2\int_{-v}^{v}e^{u/v}\cdot\frac12\,du\,dv
  =\frac12\int_0^2 v(e-e^{-1})\,dv
  =e-e^{-1}.$$

形式化约定：
- 原积分与换元后积分定义在 `defs.lean` 的 `doubleIntegral9`、
  `transformedIntegral9`；
- 命题断言原积分等于换元后的累次积分，且该累次积分等于 $e-e^{-1}$。
-/

/-- 第 9 题：$\iint_D e^{\frac{y-x}{y+x}}\,dx\,dy$
经换元化为 $\int_0^2\int_{-v}^v e^{u/v}\frac12\,du\,dv$，
且两者都等于 $e-e^{-1}$。 -/
abbrev p9_stmt : Prop :=
  doubleIntegral9 = transformedIntegral9 ∧
  transformedIntegral9 = Real.exp 1 - Real.exp (-1)

end

end awesome_exams.ma127.final.y2019_spring.p9
