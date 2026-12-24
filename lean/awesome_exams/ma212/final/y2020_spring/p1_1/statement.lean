module

public import awesome_exams.ma212.final.y2020_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_1

@[expose] public section

/-!
# MA212 2020 春 期末 选择题 1-1

原题面：下列各函数中可以作为某随机变量的分布函数的是( )。
- (A) $F_1(x)=\frac{1}{1+x^2},-\infty<x<+\infty$；
- (B) $F_2(x)=\begin{cases}\frac{x}{1+x},&x>0\\0,&x\leq 0\end{cases}$；
- (C) $F_3(x)=e^{-x},-\infty<x<+\infty$；
- (D) $F_4(x)=\frac{3}{4}+\frac{1}{2\pi}\arctan x,-\infty<x<+\infty$。

独立核算：
分布函数（累积分布函数）必须单调不减、右连续，且在 $-\infty$ 处极限为 $0$、
在 $+\infty$ 处极限为 $1$（等价地，必为某个概率测度 `μ` 的 `x ↦ μ(Iic x)`）。
- (A) $F_1(0)=1$，$F_1(1)=1/2<F_1(0)$，不单调不减，不可能是分布函数；
- (B) $F_2$ 在 $(0,\infty)$ 上严格递增且 $F_2(0)=0$，当 $x>0$ 时
  $F_2(x)=1-\frac{1}{1+x}$，故 $\lim_{x\to+\infty}F_2(x)=1$、$\lim_{x\to-\infty}F_2(x)=0$，
  且在 $x=0$ 右连续；事实上它对应密度 $f(x)=\frac{1}{(1+x)^2}\mathbf 1_{x>0}$，
  积分 $\int_0^\infty\frac{dx}{(1+x)^2}=1$，故 (B) 可以是分布函数；
- (C) $F_3(0)=1$，$F_3(-1)=e>1$，分布函数取值不能超过 $1$（且 $x\to-\infty$ 时趋于 $+\infty$），
  不是分布函数；
- (D) $x\to-\infty$ 时 $\arctan x\to-\pi/2$，故 $F_4(x)\to\frac34-\frac14=\frac12\neq0$，
  不是分布函数。

答案：(B)。
-/

/-- 第 1-1 题：只有选项 (B) 的 $F_2$ 是分布函数，选项 (A)、(C)、(D) 都不是。 -/
abbrev p1_1_stmt : Prop :=
  IsDF F2 ∧ ¬ IsDF F1 ∧ ¬ IsDF F3 ∧ ¬ IsDF F4

end

end awesome_exams.ma212.final.y2020_spring.p1_1
