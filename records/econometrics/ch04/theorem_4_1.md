[Econometrics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.1

**Depends on:** Assumption 4.1, Assumption 4.2, Result (4.5 OLS error decomposition), Theorem 2.3

**Regime.** i.i.d. linear regression with finite second moments and a sample Gram matrix of full rank almost surely; inherited: Assumption 4.1 and Assumption 4.2.

**Delivers.** Unbiasedness of OLS conditional on the regressor matrix.

**Statement.**
**Theorem 4.1 Expectation of Least Squares Estimator**
In the linear regression model (Assumption 4.2) with i.i.d. sampling (Assumption 4.1)

$$
    𝔼[\widehat{\beta} \mid 𝑿]=\beta . \qquad (4.7)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (4.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (4.2)
    \end{aligned}
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

**Proof.**
First take summation notation. Observe that under (4.1)-(4.2)

$$
    𝔼\left[Y _ {i} \mid X _ {1}, \ldots, X _ {n}\right]=𝔼\left[Y _ {i} \mid X _ {i}\right]=X _ {i}^{\prime} \beta . \qquad (4.4)
$$

The first equality states that the conditional expectation of $Y _ {i}$ given $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ only depends on $X _ {i}$ because the observations are independent across $i$. The second equality is the assumption of a linear conditional expectation.

Using definition (3.11), the conditioning theorem (Theorem 2.3), the linearity of expectations, (4.4), and properties of the matrix inverse,

$$
    \begin{aligned}
    𝔼\left[\widehat{\beta} \mid X _ {1}, \ldots, X _ {n}\right] & =𝔼\left[\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \mid X _ {1}, \ldots, X _ {n}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} 𝔼\left[\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \mid X _ {1}, \ldots, X _ {n}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} \sum _ {i=1}^{n} 𝔼\left[X _ {i} Y _ {i} \mid X _ {1}, \ldots, X _ {n}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} \sum _ {i=1}^{n} X _ {i} 𝔼\left[Y _ {i} \mid X _ {i}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \beta \cr
    & =\beta .
    \end{aligned}
$$

Now let's show the same result using matrix notation. (4.4) implies

$$
    𝔼[𝒀 \mid 𝑿]=\left(\begin{array}{c}
    \vdots \cr
    𝔼\left[Y _ {i} \mid 𝑿\right] \cr
    \vdots
    \end{array}\right)=\left(\begin{array}{c}
    \vdots \cr
    X _ {i}^{\prime} \beta \cr
    \vdots
    \end{array}\right)=𝑿 \beta . \qquad (4.5)
$$

Similarly

$$
    𝔼[𝒆 \mid 𝑿]=\left(\begin{array}{c}
    \vdots \cr
    𝔼\left[e _ {i} \mid 𝑿\right] \cr
    \vdots
    \end{array}\right)=\left(\begin{array}{c}
    \vdots \cr
    𝔼\left[e _ {i} \mid X _ {i}\right] \cr
    \vdots
    \end{array}\right)=0 .
$$

Using $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$, the conditioning theorem, the linearity of expectations, (4.5), and the properties of the matrix inverse,

$$
    \begin{aligned}
    𝔼[\widehat{\beta} \mid 𝑿] & =𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀 \mid 𝑿\right] \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝔼[𝒀 \mid 𝑿] \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \beta \cr
    & =\beta .
    \end{aligned}
$$

At the risk of belaboring the derivation, another way to calculate the same result is as follows. Insert $𝒀=𝑿 \beta+𝒆$ into the formula for $\widehat{\beta}$ to obtain

$$
    \begin{aligned}
    \widehat{\beta} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime}(𝑿 \beta+𝒆)\right) \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \beta+\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒆\right) \cr
    & =\beta+\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆 . \qquad (4.6)
    \end{aligned}
$$

This is a useful linear decomposition of the estimator $\widehat{\beta}$ into the true parameter $\beta$ and the stochastic component $\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆$.
Once again, we can calculate that

$$
    \begin{aligned}
    𝔼[\widehat{\beta}-\beta \mid 𝑿] & =𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆 \mid 𝑿\right] \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝔼[𝒆 \mid 𝑿]=0 .
    \end{aligned}
$$

Regardless of the method we have shown that $𝔼[\widehat{\beta} \mid 𝑿]=\beta$. We have shown the following theorem.

**Note (addendum).** Mathematical completion (strict exogeneity, full-rank conditioning, and complete measure-theoretic proof): Exact `Mathlib` / `StatLean` hypotheses require $n \ge k \ge 1$, $𝔼\vert e _ {i}\vert \lt \infty$ (implied by `Assumption 4.2`), **strict exogeneity** $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. (conditioning on the *entire* $n \times k$ design matrix $𝑿 = (X _ {1}, \dots, X _ {n})'$), and restriction to the $\sigma(𝑿)$-measurable full-rank event $ℰ _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (implicitly assumed to satisfy $ℙ(ℰ _ {n}) = 1$ at line 211; when $0 \lt ℙ(ℰ _ {n}) \lt 1$ as in `Example (4.7 single dummy regressor)`, $𝔼[\widehat{\beta}\mathbb{1} _ {ℰ _ {n}} \mid 𝑿] = \beta\mathbb{1} _ {ℰ _ {n}}$ a.s. and $𝔼[\widehat{\beta} \mid ℰ _ {n}] = \beta$, whereas unconditional $𝔼[\widehat{\beta}]$ does not exist—and even when $ℙ(ℰ _ {n}) = 1$ under Gaussian regressors, unconditional $𝔼\Vert\widehat{\beta}\Vert = +\infty$ at $n = k$ by `Theorem 4.3` / `Theorem 5.5`). *Why i.i.d. sampling converts individual CEF into strict exogeneity*: Under `Assumption 4.1` and (4.2), for any Borel sets $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{k})$, mutual independence of $(e _ {1}, X _ {1}), \dots, (e _ {n}, X _ {n})$ gives $𝔼\bigl[e _ {i}\prod _ {j=1}^{n}\mathbb{1} _ {B _ {j}}(X _ {j})\bigr] = 𝔼[e _ {i}\mathbb{1} _ {B _ {i}}(X _ {i})]\prod _ {j \ne i}ℙ(X _ {j} \in B _ {j}) = 𝔼[𝔼[e _ {i} \mid X _ {i}]\mathbb{1} _ {B _ {i}}(X _ {i})]\prod _ {j \ne i}ℙ(X _ {j} \in B _ {j}) = 0$; since measurable rectangles form a $\pi$-system generating $\sigma(𝑿)$, Dynkin's $\pi\text{-}\lambda$ theorem yields $𝔼[e _ {i} \mid 𝑿] = 0$ a.s. for all $i = 1, \dots, n$. On $ℰ _ {n}$, $(𝑿'𝑿)^{-1}𝑿'$ is $\sigma(𝑿)$-measurable and finite while $𝔼[\Vert 𝒆\Vert \mid 𝑿] \lt \infty$ a.s., so `Theorem 2.3` justifies $𝔼[\widehat{\beta} - \beta \mid 𝑿] = (𝑿'𝑿)^{-1}𝑿'𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. *Two sharp counterexamples when hypotheses are weakened*: (1) Under **time-series or spatial dependence**, contemporaneous $𝔼[e _ {i} \mid X _ {i}] = 0$ does **not** imply $𝔼[e _ {i} \mid 𝑿] = 0$: in a stationary Gaussian AR(1) $Y _ {i} = \beta Y _ {i-1} + e _ {i}$ (${\vert\beta\vert \lt 1}$, $X _ {i} = Y _ {i-1}$, $e _ {i} \perp (Y _ {i-1}, Y _ {i-2}, \dots){}$), $𝔼[e _ {i} \mid X _ {i}] = 0$ holds, yet $X _ {i+1} = \beta X _ {i} + e _ {i}$ depends on $e _ {i}$ so $𝔼[e _ {i} \mid 𝑿] \ne 0$ and OLS is biased in finite samples; (2) under mere **linear projection** $Y = X'\beta + e$ with $𝔼[X e] = 𝟎$ (`Definition (3.2 population linear projection)` without $𝔼[e \mid X] = 0$), taking $X \sim \mathrm{N}(0, 1)$ and $Y = X^{3}$ gives projection slope $\beta = 𝔼[X^{4}]/𝔼[X^{2}] = 3$ and $e = X^{3} - 3X$, yet $𝔼[\widehat{\beta} \mid 𝑿] = (\sum _ {i=1}^{n}X _ {i}^{4})/(\sum _ {i=1}^{n}X _ {i}^{2}) \ne 3$ a.s.

**Note.** Section 4.5 gives three calculations before the boxed theorem. The third calculation uses and derives the OLS error decomposition. Section 4.5 Expectation of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 202-207; proof lines 120-200; manuscript p. 102.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L511-L658). Also: [`theorem_4_1_random_design_strictExog`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L660-L738), [`theorem_4_1`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L432-L458)
