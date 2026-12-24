module

public import awesome_exams.ma212.final.y2023_spring.p3_4.defs
public import Mathlib.Probability.HasLaw

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-4

原题面：总体 $X$ 的概率密度为
$$f(x)=\begin{cases}\frac{2x}{\alpha^2},&0\le x\le\alpha,\\0,&\text{otherwise},\end{cases}$$
$\alpha>0$ 未知，$X_1,X_2,\cdots,X_n$ 是来自总体 $X$ 的随机样本。求：
(1) $\alpha$ 的矩估计 $\hat\alpha_M$ 与极大似然估计 $\hat\alpha_{\mathrm{MLE}}$；
(2) 已知 $k\hat\alpha_{\mathrm{MLE}}$ 是 $\alpha$ 的无偏估计，求 $k$。

独立计算（采用标准密度 $0$（otherwise）与参数空间 $\alpha>0$）：
$$E_\alpha[X]=\int_0^\alpha x\frac{2x}{\alpha^2}\,dx
=\frac{2}{\alpha^2}\cdot\frac{\alpha^3}{3}=\frac{2\alpha}{3}.$$
(1) 矩估计由 $\frac{2\hat\alpha_M}{3}=\bar X$ 得
$$\hat\alpha_M=\frac32\bar X.$$
似然函数当 $\alpha\ge\max_i x_i$ 时
$L(\alpha)=\prod_i \frac{2x_i}{\alpha^2}
=2^n(\prod_i x_i)\alpha^{-2n}$，其他情形为 $0$；
它在 $(\max_i x_i,\infty)$ 上严格递减，故最大值在
$\hat\alpha_{\mathrm{MLE}}=\max_i X_i$ 处取得。
（形式化中假设 $x_i>0$；连续总体的样本出现 $0$ 的概率为 $0$，若含 $0$ 则所有
正参数下似然均为 $0$。）
(2) 对总体分布 $F(x)=x^2/\alpha^2$（$0\le x\le\alpha$），
$M=\max_i X_i$ 的分布函数为 $(x/\alpha)^{2n}$，密度
$\frac{2n x^{2n-1}}{\alpha^{2n}}$，故
$$E(M)=\int_0^\alpha x\frac{2n x^{2n-1}}{\alpha^{2n}}\,dx
=\frac{2n}{2n+1}\alpha.$$
令 $kE(M)=\alpha$ 得 $k=\frac{2n+1}{2n}$。
答案：$\hat\alpha_M=\frac32\bar X$，
$\hat\alpha_{\mathrm{MLE}}=\max_i X_i$，$k=\frac{2n+1}{2n}$。
-/

/-- 3-4(1)：矩估计为 $\frac32\bar X$，最大似然估计为样本最大值。 -/
abbrev p3_4_1_stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ),
    (∀ i : ι, 0 < x i) →
    (∀ a : ℝ,
        IsMomentEstimator34 x a ↔ a = (3 / 2 : ℝ) * sampleMean34 x) ∧
      (∀ a : ℝ, IsMLE34 x a ↔ a = sampleMax34 x)

/-- 3-4(2)：$k\hat\alpha_{\mathrm{MLE}}$ 为 $\alpha$ 的无偏估计当且仅当
$k=\frac{2n+1}{2n}$。 -/
abbrev p3_4_2_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (α k : ℝ),
    0 < α →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin n → Ω → ℝ),
      (∀ i : Fin n, HasLaw (X i) (popMeasure34 α) P) →
      iIndepFun X P →
      (∫ ω : Ω,
          k * sampleMax34 (fun i : Fin n => X i ω) ∂P = α ↔
        k = (2 * (n : ℝ) + 1) / (2 * (n : ℝ)))

/-- 第 3-4 题：两个小问的结论同时成立。 -/
abbrev p3_4_stmt : Prop := p3_4_1_stmt ∧ p3_4_2_stmt

end

end awesome_exams.ma212.final.y2023_spring.p3_4
