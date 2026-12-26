module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p4

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2018 春 期中（第 2 套）第四题

原题面：利用级数求极限
$$\lim_{x\to 0}\frac{\ln(1+x^2)}{1-\cos x}.$$

答案：**$2$**。展开
$$\ln(1+x^2)=x^2-\frac{x^4}{2}+\frac{x^6}{3}-\cdots,\qquad
  1-\cos x=\frac{x^2}{2!}-\frac{x^4}{4!}+\cdots,$$
故
$$\frac{\ln(1+x^2)}{1-\cos x}
 =\frac{x^2-\frac{x^4}{2}+\cdots}{\frac{x^2}{2}-\frac{x^4}{24}+\cdots}
 \to 2\qquad(x\to0).$$

形式化约定：因 $x=0$ 处分母为 $0$，极限取去心邻域
`𝓝[≠] 0`，结论为 `Tendsto ... (𝓝[≠] 0) (𝓝 2)`。
-/

/-- 第 4 题：$\displaystyle\lim_{x\to 0}\frac{\ln(1+x^2)}{1-\cos x}=2$。 -/
abbrev p4_stmt : Prop :=
  Tendsto (fun x : ℝ => Real.log (1 + x ^ 2) / (1 - Real.cos x))
    (𝓝[≠] (0 : ℝ)) (𝓝 2)

end

end awesome_exams.ma127.midterm.y2018_spring_2.p4
