module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_2

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2025 春 期中 选择题 1-2

原题面：设 $k$ 为常数，考虑极限
$$\lim_{(x,y)\to(0,0)}\frac{xy^2\sin(kx)}{x^2+y^4},$$
则 (A) 极限不存在；(B) 极限为 $1/2$；(C) 极限为 $0$；(D) 以上都不对。

答案：**(C) 极限为 $0$**（对任意常数 $k$；无答案文件，主代理演算核定）。
由 $|\sin(kx)|\le|kx|$ 得
$$\left|\frac{xy^2\sin(kx)}{x^2+y^4}\right|
 \le|k|\,\frac{x^2y^2}{x^2+y^4}
 \le|k|\,y^2\longrightarrow0,$$
故极限为 $0$。

形式化约定：
- 命题对一切 $k:\mathbb R$ 断言上述二元函数在 $(0,0)$ 附近
  （除去 $(0,0)$）收敛于 $0$；
- 分子分母按题面原式书写（不约分），使用
  `Tendsto ... (𝓝[≠] (0,0)) (𝓝 0)`。
-/

/-- 第 1-2 题（正确选项 C）：对任意常数 $k$，
$\lim_{(x,y)\to(0,0)}\frac{xy^2\sin(kx)}{x^2+y^4}=0$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ k : ℝ,
    Tendsto
      (fun p : ℝ × ℝ =>
        p.1 * p.2 ^ 2 * Real.sin (k * p.1) / (p.1 ^ 2 + p.2 ^ 4))
      (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ))

end

end awesome_exams.ma127.midterm.y2025_spring.p1_2
