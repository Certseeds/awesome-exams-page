module

public import awesome_exams.ma127.final.y2019_spring.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p3_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2019 春 期末 填空题 3-1

原题面：
$$\lim_{(x,y)\to(0,0)}
  \frac{\sqrt{x^2+y^2+1}-1}{x^2+y^2}=\underline{\quad\quad\quad}.$$

答案：$\dfrac12$。

计算：令 $t=x^2+y^2\to0^+$，有理化得
$$\frac{\sqrt{1+t}-1}{t}
  =\frac{1}{\sqrt{1+t}+1}\to\frac12.$$

形式化约定：
- 表达式 `f3_1` 定义在 `defs.lean`；
- 二元极限按乘积空间 $\mathbb R^2$ 的拓扑，使用去心邻域 `𝓝[≠] (0,0)`；
- 命题断言极限为 $1/2$。
-/

/-- 第 3-1 题：$\lim_{(x,y)\to(0,0)}
\frac{\sqrt{x^2+y^2+1}-1}{x^2+y^2}=\frac12$。 -/
abbrev p3_1_stmt : Prop :=
  Tendsto (fun p : ℝ × ℝ => f3_1 p.1 p.2)
    (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (1 / 2 : ℝ))

end

end awesome_exams.ma127.final.y2019_spring.p3_1
