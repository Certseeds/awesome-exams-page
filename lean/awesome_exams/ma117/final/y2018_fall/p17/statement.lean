module

public import awesome_exams.ma117.final.y2018_fall.p17.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p17

@[expose] public section

/-!
# MA117 2018 秋 期末 第十七题（伯努利微分方程）

原题面：The Bernoulli equation
$$\frac{dy}{dx}+P(x)y=Q(x)y^n,\qquad n>1,$$
can be transformed into the linear equation using the substitution
$u=y^{1-n}$. Solve the equation
$$x^2y'+2xy=y^3.$$

计算：将方程改写为
$$y'+\frac2x\,y=\frac1{x^2}y^3\qquad(x\ne0),$$
这是 $n=3$、$P(x)=\frac2x$、$Q(x)=\frac1{x^2}$ 的伯努利方程。令
$u=y^{1-3}=y^{-2}$，则 $u'=-2y^{-3}y'$，代入得线性方程
$$u'-\frac4x\,u=-\frac{2}{x^2}.$$
其齐次方程 $u'=\frac4x u$ 的解为 $u=Cx^4$；观察特解 $u=\frac{2}{5x}$，
故
$$u=\frac{2}{5x}+Cx^4.$$
于是非零通解为
$$y=\pm\frac{1}{\sqrt{\dfrac{2}{5x}+Cx^4}},$$
其中 $C\in\mathbb R$ 为任意常数（要求根号内表达式在所考虑区间上为正）。
此外 $y\equiv0$ 也是原方程的平凡解（代入显然成立），参考答案未单列它。

形式化约定：

- 右端 `rhs`、解谓词 `SolvesODE`、通解分支 `fam`、`PositiveRadicand`
  定义在 `defs.lean` 中；
- 对任意非空开连通（即非空开区间或开半轴）且不含 $0$ 的区域
  $I\subseteq\mathbb R\setminus\{0\}$（满足 `IsOpen I`、`IsPreconnected I`、
  `I.Nonempty`、`(0 : ℝ) ∉ I`）刻画方程在 $I$ 上的全部局部解：
  这同时覆盖 $C>0$、$C=0$、$C<0$ 的局部爆破解（例如 $I=(0,(-2/(5C))^{1/5})$）
  以及 $x<0$ 区域（例如 $C>0$ 时 $I=(-\infty,-(2/(5C))^{1/5})$）的解；
- 命题断言三件事：
  1. $y\equiv0$ 是 $I$ 上的解；
  2. 对任意 $C\in\mathbb R$，若 `PositiveRadicand I C`，则 `fam C` 与 `-fam C`
     都是 $I$ 上的解；
  3. 反之，$I$ 上任意解 $y$ 要么在 $I$ 上恒为 $0$，要么存在 $C$ 使
     `PositiveRadicand I C` 且 $y$ 在 $I$ 上恒等于 `fam C` 或 `-fam C`。
-/

/-- 第 17 题：对任意不含 $0$ 的非空开区间（含开半轴）$I\subseteq\mathbb R\setminus\{0\}$，
方程 $x^2y'+2xy=y^3$ 在 $I$ 上的解集恰好为 $y\equiv0$ 与
$y=\pm\bigl(2/(5x)+Cx^4\bigr)^{-1/2}$（$C\in\mathbb R$，且根号内表达式在 $I$ 上恒正）。 -/
abbrev p17_stmt : Prop :=
  ∀ I : Set ℝ, IsOpen I → IsPreconnected I → I.Nonempty → (0 : ℝ) ∉ I →
    SolvesODE I (fun _ : ℝ => 0) ∧
    (∀ C : ℝ, PositiveRadicand I C →
      SolvesODE I (fam C) ∧ SolvesODE I (fun x : ℝ => -fam C x)) ∧
    (∀ y : ℝ → ℝ, SolvesODE I y →
      (∀ x ∈ I, y x = 0) ∨
      ∃ C : ℝ, PositiveRadicand I C ∧
        ((∀ x ∈ I, y x = fam C x) ∨
         (∀ x ∈ I, y x = -fam C x)))

end

end awesome_exams.ma117.final.y2018_fall.p17
