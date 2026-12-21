module

public import awesome_exams.ma127.final.y2019_spring.p10.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p10

@[expose] public section

/-!
# MA127 2019 春 期末 第 10 题

原题面：考虑曲线积分
$$\int_{(1,1,1)}^{(1,3,\pi)}
  e^x\ln y\,dx+\left(\frac{e^x}{y}+\sin z\right)dy+y\cos z\,dz.$$
- 10-1：证明该微分形式是恰当的；
- 10-2：计算该积分。

独立核算（与参考答案一致）：
势函数可取
$$F(x,y,z)=e^x\ln y+y\sin z.$$
验证：$F_x=e^x\ln y=P$，$F_y=e^x/y+\sin z=Q$，$F_z=y\cos z=R$。
故微分形式在 $y>0$ 上恰当；由线积分基本定理，
$$\int_A^B P\,dx+Q\,dy+R\,dz=F(B)-F(A)
 =F(1,3,\pi)-F(1,1,1)
 =e\ln3+3\sin\pi-(e\ln1+\sin1)
 =e\ln3-\sin1.$$

形式化约定：
- 恰当性按“存在势函数 $F$（在定义域 $y>0$ 上可微且偏导数为
  $P,Q,R$）”定义（`IsExactOn10`）；
- 10-2 量化所有从 $(1,1,1)$ 到 $(1,3,\pi)$、位于 $y>0$ 区域内、
  一阶导数连续的可微参数曲线，断言线积分值均为
  $e\ln 3-\sin 1$（体现恰当形式的路径无关性）；
- 说明：参考答案的势函数推导过程有若干笔误（如混写 $h(y)$、$h(z)$），
  但其最终势函数 $e^x\ln y+y\sin z$ 及积分值经独立核算正确。
-/

/-- 第 10-1 题：微分形式在 $y>0$ 区域上是恰当的。 -/
abbrev p10_1_stmt : Prop :=
  IsExactOn10 P10 Q10 R10 domain10

/-- 第 10-2 题：沿任意从 $(1,1,1)$ 到 $(1,3,\pi)$ 的 $y>0$ 光滑曲线，
该曲线积分等于 $e\ln 3-\sin 1$。 -/
abbrev p10_2_stmt : Prop :=
  ∀ (γ γ' : ℝ → Point3) (a b : ℝ),
    a ≤ b →
    (∀ t : ℝ, HasDerivAt γ (γ' t) t) →
    Continuous γ' →
    γ a = start10 →
    γ b = end10 →
    (∀ t ∈ Set.uIcc a b, 0 < (γ t) 1) →
    lineIntegral10 γ γ' a b = Real.exp 1 * Real.log 3 - Real.sin 1

/-- 第 10 题总命题：10-1 与 10-2 的合取。 -/
abbrev p10_stmt : Prop :=
  p10_1_stmt ∧ p10_2_stmt

end

end awesome_exams.ma127.final.y2019_spring.p10
