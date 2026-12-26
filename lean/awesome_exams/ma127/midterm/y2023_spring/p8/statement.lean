module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p8

@[expose] public section

/-!
# MA127 2023 春 期中 第八题

原题面：利用已知 Taylor 展开，写出函数
$$f(x)=\frac{4}{x^2-2x+5}+\ln x$$
在 $x=1$ 处、区间 $(0,2)$ 内的 Taylor 级数。

答案：
$$f(x)=\sum_{n=0}^{\infty}\frac{(-1)^n}{4^n}(x-1)^{2n}
       +\sum_{n=1}^{\infty}\frac{(-1)^{n-1}}{n}(x-1)^n,
  \qquad x\in(0,2).$$
推导：
$$\frac{4}{(x-1)^2+4}=\frac1{1+\frac{(x-1)^2}{4}}
 =\sum_{n=0}^{\infty}\frac{(-1)^n}{4^n}(x-1)^{2n},
  \qquad \frac{(x-1)^2}{4}<1,$$
$$\ln x=\ln(1+(x-1))
 =\sum_{n=1}^{\infty}\frac{(-1)^{n-1}}{n}(x-1)^n,
  \qquad |x-1|<1\iff 0<x<2.$$

形式化约定：
- `f8` 见 `defs.lean`；
- 命题拆成两个 `HasSum` 断言，分别给出有理部分与对数部分在
  $x\in(0,2)$ 上的级数和，二者相加即得 $f(x)$ 的 Taylor 级数
  （第一式对 $|x-1|<2$ 成立，第二式对 $0<x<2$ 成立）；
- 第二式已用下标平移 $m=n+1$（$n\ge0$）对齐原题从 $n=1$ 起的求和。
-/

/-- 第 8 题：在 $x\in(0,2)$ 上，
$f(x)=\sum_{n\ge0}\frac{(-1)^n}{4^n}(x-1)^{2n}
+\sum_{n\ge1}\frac{(-1)^{n-1}}{n}(x-1)^n$。 -/
abbrev p8_stmt : Prop :=
  ∀ x : ℝ, 0 < x → x < 2 →
    HasSum
        (fun n : ℕ =>
          (-1 : ℝ) ^ n / (4 : ℝ) ^ n * (x - 1) ^ (2 * n))
        (4 / (x ^ 2 - 2 * x + 5)) ∧
      HasSum
        (fun n : ℕ =>
          (-1 : ℝ) ^ n * (x - 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (Real.log x)

end

end awesome_exams.ma127.midterm.y2023_spring.p8
