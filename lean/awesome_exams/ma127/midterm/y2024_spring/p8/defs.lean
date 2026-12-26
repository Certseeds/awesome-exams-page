module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p8

@[expose] public section

/-!
# MA127 2024 春 期中 第八题的给定对象

原题面：求
$$\sum_{n=1}^{\infty}\frac{1}{3^n+(-2)^n}\cdot\frac{x^n}{n}$$
的收敛域。

通项记为（指标平移 $m=n+1$）
$$a_{n+1}(x)=\frac{x^{n+1}}{(n+1)\bigl(3^{n+1}+(-2)^{n+1}\bigr)}.$$
由 $3^m+(-2)^m=3^m\bigl(1+(-2/3)^m\bigr)$ 及
$\bigl|1+(-2/3)^m\bigr|^{1/m}\to1$、$m^{1/m}\to1$，得收敛半径 $R=3$。
端点：$x=3$ 时通项为
$\frac{1}{(n+1)(1+(-2/3)^{n+1})}\sim\frac1{n+1}$，级数发散；
$x=-3$ 时通项为
$\frac{(-1)^{n+1}}{(n+1)(1+(-2/3)^{n+1})}$，与
$\frac{(-1)^{n+1}}{n+1}$ 的差绝对值可和，故条件收敛。
收敛域为 $[-3,3)$。

级数收敛按通常部分和极限语义 `SummationFilter.conditional ℕ` 表示。
-/

/-- 第 8 题幂级数通项
$\dfrac{x^{n+1}}{(n+1)(3^{n+1}+(-2)^{n+1})}$。 -/
noncomputable def term8 (x : ℝ) (n : ℕ) : ℝ :=
  x ^ (n + 1) /
    (((n + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)))

end

end awesome_exams.ma127.midterm.y2024_spring.p8
