[Econometrics: records](../README.md) / [`ch24`](../ch24.md) / part 1 of 3

### Definition 24.1

**Depends on:** none

**Statement.**
**Definition 24.1** The **conditional median** of $Y$ given $X=x$ is the value $m(x)=$ med $[Y \mid X=x]$ such that $ℙ[Y \leq m(x) \mid X=x]=0.5$.

**Note (addendum).** Mathematical completion: Measure-theoretically, conditioning on $\lbrace X = x\rbrace$ when $ℙ[X = x] = 0$ is formalized via a regular conditional probability kernel $\kappa _ {Y \mid X}(x, B)$ on the Polish space $ℝ$ (`ProbabilityTheory.condDistrib` in Mathlib, uniquely determined for $P _ {X}$-a.e. $x$) with conditional CDF $F(y \mid x) := \kappa _ {Y \mid X}(x, (-\infty, y])$. The literal equation $F(m(x) \mid x) = 0.5$ can fail to have a solution if $F(\cdot \mid x)$ has atoms (e.g., $Y \mid X = x \sim \mathrm{Bernoulli}(0.7){}$) and can have an interval of solutions if $F(\cdot \mid x)$ is flat at height ${0.5}$ (e.g., $\frac{1}{2}\mathrm{Uniform}[-2,-1] + \frac{1}{2}\mathrm{Uniform}[1,2]$ yields $[-1, 1]$). The canonical generalized conditional median valid for every joint law (`hansen_2022_probabilitystatistics :: Definition 11.2`; van der Vaart (1998, Lemma 21.1)) is $m(x) := \inf\lbrace y \in ℝ : F(y \mid x) \ge 0.5\rbrace \in ℝ$, which is Borel measurable in $x$ (since $\lbrace x : m(x) \le y\rbrace = \lbrace x : F(y \mid x) \ge 0.5\rbrace$ by right-continuity of $F(\cdot \mid x){}$), satisfies $F(m(x)- \mid x) \le 0.5 \le F(m(x) \mid x)$, solves $F(m(x) \mid x) = 0.5$ whenever $F(\cdot \mid x)$ is continuous at $m(x)$, and is the unique solution to $F(m \mid x) = 0.5$ if and only if $F(m(x) \mid x) = 0.5 \lt F(m(x) + \varepsilon \mid x)$ for every ${\varepsilon \gt 0}$ ($F(m(x) - \varepsilon \mid x) \lt 0.5$ always holds).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 19-19; manuscript p. 789.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (24.2 median regression model)

**Depends on:** Definition 24.1

**Statement.**
We can write the relationship between $Y$ and $X$ as the **median regression model**:

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 .
    \end{aligned}
$$

As stated this is simply a definitional framework. $m(X)$ is the conditional median given the random variable $X$. The error $e$ is the deviation of $Y$ from its conditional median and by definition has a conditional median of zero.

**Note (addendum).** Mathematical completion: Well-posedness of $e = Y - m(X)$ as a random variable requires $x \mapsto m(x)$ to be Borel measurable (which holds automatically for $m(x) = \inf\lbrace y \in ℝ : F(y \mid x) \ge 0.5\rbrace$ from a regular conditional distribution). By translation equivariance $\lbrace Y - m(x) \le u\rbrace = \lbrace Y \le m(x) + u\rbrace$, the conditional CDF of $e$ given $X = x$ is $F _ {e \mid X}(u \mid x) = F(m(x) + u \mid x)$, so $\mathop{\mathrm{med}}\nolimits[e \mid X] = 0$ holds $P _ {X}$-almost surely in the generalized sense $F _ {e \mid X}(0- \mid X) \le 0.5 \le F _ {e \mid X}(0 \mid X)$ (with exact equality $ℙ[e \le 0 \mid X] = 0.5$ $P _ {X}$-a.s. when $F(\cdot \mid X)$ is continuous at $m(X){}$). Unlike conditional expectation (`Definition (2.6 conditional expectation from a density)`), this decomposition requires no integrability condition $𝔼\vert Y\vert \lt \infty$ (for instance, $e \mid X \sim \mathrm{Cauchy}(0, 1)$ is well-posed).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 23-32; manuscript p. 789-790.

---

### Definition (24.2 linear median regression model)

**Depends on:** Definition 24.1, Definition (24.2 median regression model)

**Statement.**
We call $m(x)$ the **median regression function**. In general it can take any shape. However, for practical convenience we focus on models which are linear in parameters $m(x)=x^{\prime} \beta$. (This is not fundamentally restrictive as it allows series approximations.) This gives rise to the **linear median regression model**:

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (24.1)\cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Point identification of $\beta \in ℝ^{k}$ from the conditional median restriction $\mathop{\mathrm{med}}\nolimits[Y \mid X] = X^{\prime}\beta$ ($P _ {X}$-a.s.) requires two conditions: (1) ${0}$ is the unique conditional median of $e$ given $X$ with positive probability across linearly independent regressor directions—for instance, $F _ {e \mid X}(-\varepsilon \mid X) \lt 0.5 \lt F _ {e \mid X}(\varepsilon \mid X)$ for all ${\varepsilon \gt 0}$ $P _ {X}$-a.s.—so $m(X) = X^{\prime}\beta$ is uniquely pinned down $P _ {X}$-a.s., and (2) no-collinearity of $X$, i.e. $ℙ[X^{\prime}d = 0] \lt 1$ for every $d \in ℝ^{k} \setminus \lbrace0\rbrace$ (implied by $𝔼[XX^{\prime}] \gt 0$ when $𝔼\Vert X\Vert^{2} \lt \infty$, though no moments of $(Y, X)$ are needed for distributional identification itself).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 34-41; manuscript p. 790.

---

### Definition (24.2 sign function)

**Depends on:** none

**Statement.**
Define the sign function

$$
    \frac{d}{d x}\vert x\vert=\mathop{\mathrm{sgn}}\nolimits(x)=\left\lbrace\begin{array}{cc}
    \mathbb{1}\lbrace x\gt0\rbrace-\mathbb{1}\lbrace x\lt0\rbrace, & x \neq 0 \cr
    0 & x=0 .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto \vert x\vert$ has left derivative $-1$ and right derivative $+1$ at $x = 0$, it is not classically differentiable at ${0}$ (writing $\frac{d}{dx}\vert x\vert = \mathop{\mathrm{sgn}}\nolimits(x)$ at $x = 0$ is a convention rather than a two-sided limit). In convex analysis, the convex subdifferential of $\vert\cdot\vert$ is $\partial\vert x\vert = \lbrace\mathop{\mathrm{sgn}}\nolimits(x)\rbrace$ for $x \ne 0$ and the closed interval $\partial\vert0\vert = [-1, 1]$ at $x = 0$; setting $\mathop{\mathrm{sgn}}\nolimits(0) = 0$ selects the symmetric midpoint of ${\partial\vert0\vert}$ and defines a bounded Borel-measurable weak derivative ($\vert\mathop{\mathrm{sgn}}\nolimits(x)\vert \le 1$, $\vert b\vert - \vert a\vert = \int _ {a}^{b}\mathop{\mathrm{sgn}}\nolimits(u)\thinspace du$ for all $a, b \in ℝ$).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 47-54; manuscript p. 790.

---

### Theorem 24.1

**Depends on:** Definition 24.1, Definition (24.2 median regression model), Definition (24.2 linear median regression model), Definition (24.2 sign function)

**Regime.** continuous unconditional distribution of Y or conditional distribution F(y &#124; x) continuous in y; E&#124;Y&#124; < infty for L1-loss minimization; linear conditional median med[Y &#124; X] = X'beta for (24.6)

**Delivers.** zero-expected-sign characterizations and L1-loss minimization representations of the unconditional median, conditional median, and linear median regression coefficient

**Statement.**
**Theorem 24.1** Assume $Y$ is continuously distributed. Then the median $m$ satisfies

$$
    𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-m)]=0 . \qquad (24.2)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ it satisfies

$$
    m=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\vert Y-\theta\vert . \qquad (24.3)
$$

If the conditional distribution $F(y \mid x)$ of $Y$ given $X=x$ is continuous in $y$ the conditional median error $e=Y-m(X)$ satisfies

$$
    𝔼[\mathop{\mathrm{sgn}}\nolimits(e) \mid X]=0 . \qquad (24.4)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ the conditional median satisfies

$$
    m(x)=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼[\vert Y-\theta\vert \mid X=x] . \qquad (24.5)
$$

If ( $Y, X$ ) satisfy the linear median regression model (24.1) and $E\vert Y\vert\lt\infty$ then the coefficient $\beta$ satisfies

$$
    \beta=\underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left\vert Y-X^{\prime} b\right\vert . \qquad (24.6)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (24.1)\cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 .
    \end{aligned}
$$

**Proof.**
Since $ℙ[Y=m]=0$,

$$
    𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-m)]=𝔼[\mathbb{1}\lbrace Y\gt m\rbrace]-𝔼[\mathbb{1}\lbrace Y\lt m\rbrace]=ℙ[Y\gt m]-ℙ[Y\lt m]=\frac{1}{2}-\frac{1}{2}=0
$$

which is (24.2).

Exchanging integration and differentiation

$$
    \frac{d}{d \theta} 𝔼\vert Y-\theta\vert=𝔼\left[\frac{d}{d \theta}\vert Y-\theta\vert\right]=𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]=0,
$$

the final equality at $\theta=m$ by (24.2). This is the first order condition for an optimum. Since $𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]=$ $1-2 ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second order condition shows that $m$ is the unique minimizer. This is (24.3).

(24.4) and (24.5) follow by similar arguments using the conditional distribution. (24.6) follows from (24.5) under the assumption that $\mathop{\mathrm{med}}\nolimits[Y \mid X]=X^{\prime} \beta$.

**Note (printed slip).** In the proof of (24.3), the display prints $\text{"}𝔼[\frac{d}{d \theta}\vert Y-\theta\vert]=𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]$", omitting the minus sign from applying the chain rule to $\vert Y-\theta\vert$.

**Note (addendum).** The proof argues that because $𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]=1-2ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second-order condition makes $m$ the unique minimizer. Because the derivative of $𝔼\vert Y-\theta\vert$ has the opposite sign, a decreasing first derivative would correspond to a maximizer rather than a minimizer.

**Note (addendum).** Mathematical completion (complete directional-derivative proof and uniqueness hypotheses): (1) *Uniqueness caveat*: Mere continuity of $F$ implies $ℙ[Y = \theta] = 0$ (so (24.2) holds at every solution of $F(m) = 1/2$), but does *not* imply $m$ is the unique minimizer in (24.3): for $f(y) = \frac{1}{2}\mathbb{1} _ {[-2,-1]\cup[1,2]}(y)$, $F$ is continuous yet $F(\theta) = 1/2$ for all $\theta \in [-1, 1]$, giving $\mathop{\mathrm{argmin}}\nolimits _ {\theta}𝔼\vert Y - \theta\vert = [-1, 1]$. (2) *General distribution derivation of (24.3)*: Assume $𝔼\vert Y\vert \lt \infty$ (allowing arbitrary discontinuous $F$). Since $\vert Y - \theta\vert \le \vert Y\vert + \vert\theta\vert \in L^{1}$, $R(\theta) := 𝔼\vert Y - \theta\vert$ is finite and convex on $ℝ$. For $h \gt 0$, $\frac{\vert Y - (\theta + h)\vert - \vert Y - \theta\vert}{h}$ is bounded in $[-1, 1]$ and converges pointwise as $h \downarrow 0$ to $\mathbb{1}\lbrace Y \le \theta\rbrace - \mathbb{1}\lbrace Y \gt \theta\rbrace = 2\mathbb{1}\lbrace Y \le \theta\rbrace - 1$, while $\frac{\vert Y - \theta\vert - \vert Y - (\theta - h)\vert}{h} \to \mathbb{1}\lbrace Y \lt \theta\rbrace - \mathbb{1}\lbrace Y \ge \theta\rbrace = 2\mathbb{1}\lbrace Y \lt \theta\rbrace - 1$. By Lebesgue's Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`), the right and left derivatives are $R _ {+}^{\prime}(\theta) = 2F(\theta) - 1$ and $R _ {-}^{\prime}(\theta) = 2F(\theta-) - 1$. By convexity of $R$, $\theta^{\ast} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in ℝ} R(\theta) \iff R _ {-}^{\prime}(\theta^{\ast}) \le 0 \le R _ {+}^{\prime}(\theta^{\ast}) \iff F(\theta^{\ast}-) \le 1/2 \le F(\theta^{\ast})$ (`hansen_2022_probabilitystatistics :: Definition (11.13 quantile interval)`), and $\theta^{\ast} = m$ is the *unique* minimizer if and only if $F(m - \varepsilon) \lt 1/2 \lt F(m + \varepsilon)$ for all ${\varepsilon \gt 0}$ (when $F$ is continuous at $\theta$, $R^{\prime}(\theta) = 2F(\theta) - 1 = -𝔼[\mathop{\mathrm{sgn}}\nolimits(Y - \theta)]$ is continuous and nondecreasing, correcting the printed sign slip). (3) *Conditional and linear parts (24.4)–(24.6)*: Applying the unconditional result to a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ (since $𝔼\vert Y\vert \lt \infty \implies 𝔼[\vert Y\vert \mid X = x] \lt \infty$ for $P _ {X}$-a.e. $x$) yields (24.4) $P _ {X}$-a.s. when $F(\cdot \mid X)$ is continuous at $m(X)$ and (24.5) with unique minimizer $m(x)$ iff $F(m(x) - \varepsilon \mid x) \lt 1/2 \lt F(m(x) + \varepsilon \mid x)$ (${\forall \varepsilon \gt 0}$). For (24.6), finite-valuedness of $𝔼\vert Y - X^{\prime}b\vert$ for all $b \in ℝ^{k}$ additionally requires $𝔼\Vert X\Vert \lt \infty$ (counterexample: $\beta = 0$, $Y = e \sim \mathrm{Laplace}(0, 1) \perp X \sim \mathrm{Cauchy}(0, 1)$ has $𝔼\vert Y\vert = 1 \lt \infty$ yet $𝔼\vert Y - Xb\vert = +\infty$ for all $b \ne 0$); under $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert X\Vert \lt \infty$, `Theorem 2.1` and (24.5) give $𝔼\vert Y - X^{\prime}b\vert = 𝔼[𝔼[\vert Y - X^{\prime}b\vert \mid X]] \ge 𝔼[𝔼[\vert Y - X^{\prime}\beta\vert \mid X]] = 𝔼\vert Y - X^{\prime}\beta\vert$, with unique minimizer $\beta$ when $F(\cdot \mid X)$ is strictly increasing across ${1}/2$ $P _ {X}$-a.s. and $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \ne 0$.

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 56-84; proof lines 636-652; manuscript p. 790.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L533-L551). Also: [`theorem_24_1`](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L431-L472)

---

### Definition (24.2 best linear median predictor)

**Depends on:** Definition (24.2 linear median regression model), Definition (24.2 sign function)

**Statement.**
In applications the linear assumption $X^{\prime} \beta$ is unlikely to be valid except in a saturated dummy variable regression. Thus in practice we should view a linear model as a useful approximation rather than a literal truth. To allow the model to be an approximation we define the coefficient $\beta$ as the **best linear median predictor**

$$
    \beta \stackrel{\text { def }}{=} \underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left\vert Y-X^{\prime} b\right\vert . \qquad (24.7)
$$

This equals the true conditional median coefficient when the conditional median is linear, but is defined for general distributions satisfying $E\vert Y\vert\lt\infty$. The first order condition for minimization implies that

$$
    𝔼[X \mathop{\mathrm{sgn}}\nolimits(e)]=0 . \qquad (24.8)
$$

**Note (addendum).** Mathematical completion: Three conditions govern well-posedness of (24.7)–(24.8): (1) *Finiteness*: $M(b) := 𝔼\vert Y - X^{\prime}b\vert \lt \infty$ for all $b \in ℝ^{k}$ requires $𝔼\Vert X\Vert \lt \infty$ in addition to $𝔼\vert Y\vert \lt \infty$ (via $\vert Y - X^{\prime}b\vert \le \vert Y\vert + \Vert X\Vert\Vert b\Vert$). (2) *Existence on* $ℝ^{k}$: When $X$ is non-collinear ($ℙ[X^{\prime}u = 0] \lt 1$ for all $u \in 𝕊^{k-1}$), continuity of $u \mapsto 𝔼\vert X^{\prime}u\vert$ on the compact unit sphere $𝕊^{k-1}$ gives $c _ {0} := \inf _ {\Vert u\Vert=1}𝔼\vert X^{\prime}u\vert \gt 0$, so $M(b) \ge c _ {0}\Vert b\Vert - 𝔼\vert Y\vert \to +\infty$ as $\Vert b\Vert \to \infty$ (coercivity), guaranteeing a nonempty compact minimizer set. (3) *First-order condition (24.8)*: Exact equality $𝔼[X\mathop{\mathrm{sgn}}\nolimits(e)] = 0$ additionally requires $ℙ[Y = X^{\prime}\beta] = 0$ (no probability mass on the fitted hyperplane, so $b \mapsto \vert Y - X^{\prime}b\vert$ is a.s. differentiable at $\beta$ with integrable envelope $\Vert X\Vert$); if $ℙ[e = 0] \gt 0$, only the convex subgradient inclusion $0 \in \lbrace-𝔼[X(\mathop{\mathrm{sgn}}\nolimits(e) + V\mathbb{1}\lbrace e = 0\rbrace)] : \vert V\vert \le 1 \text{ measurable}\rbrace$ holds (counterexample: $X \equiv 1$ and $ℙ[Y = 0] = 0.6, ℙ[Y = 1] = 0.4$ has unique minimizer $\beta = 0$, yet $𝔼[X\mathop{\mathrm{sgn}}\nolimits(Y - \beta)] = 0.4 \ne 0$).

**Note.** Here $e = Y - X'\beta$ denotes the error relative to the best linear median predictor. Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 94-104; manuscript p. 791.

---

### Definition (24.3 LAD estimator)

**Depends on:** Definition (24.2 linear median regression model), Definition (24.2 best linear median predictor)

**Statement.**
Theorem 24.1 shows that in the linear median regression model the median regression coefficient minimizes $M(\beta)=𝔼\left\vert Y-X^{\prime} \beta\right\vert$, the expected absolute error. The sample estimator of this function is the average of absolute errors

$$
    M _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left\vert Y _ {i}-X _ {i}^{\prime} \beta\right\vert .
$$

This is similar to the classical average of squared errors function but instead is the average of absolute errors. By not squaring the errors, $M _ {n}(\beta)$ puts less penalty on large errors relative to the average of squared errors function.

Since $\beta$ minimizes $M(\beta)$ which is estimated by $M _ {n}(\beta)$ the m-estimator for $\beta$ is the minimizer of $M _ {n}(\beta)$ :

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} M _ {n}(\beta) .
$$

This is called the **Least Absolute Deviations (LAD)** estimator of $\beta$ as it minimizes the sum of absolute "deviations" of $Y _ {i}$ from the fitted value $X _ {i}^{\prime} \beta$. The function $\widehat{m}(x)=x^{\prime} \widehat{\beta}$ is the **median regression** estimator.

**Note (addendum).** Mathematical completion: Splitting $Y _ {i} - X _ {i}^{\prime}\beta = u _ {i} - v _ {i}$ with $u _ {i}, v _ {i} \ge 0$ rewrites LAD minimization over $ℝ^{k}$ as the bounded-below linear program $\min _ {\beta \in ℝ^{k},\thinspace u, v \in ℝ _ {+}^{n}} n^{-1}\sum _ {i=1}^{n}(u _ {i} + v _ {i})$ subject to $𝑿\beta + u - v = 𝒀$ (dual: $\max _ {d \in [-1, 1]^{n} : 𝑿^{\prime}d = 0} n^{-1}𝒀^{\prime}d$), so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} M _ {n}(\beta)$ is always nonempty (and compact iff $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$). By convex subdifferential calculus (Koenker and Bassett (1978, Theorem 3.1); Koenker (2005, Theorem 2.1)), $\widehat{\beta}$ minimizes $M _ {n}$ if and only if there exist multipliers $w _ {i} \in [-1, 1]$ on the zero-residual set $𝒵 := \lbrace i : \widehat{e} _ {i} = 0\rbrace$ such that $\sum _ {i \notin 𝒵} X _ {i}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i}) + \sum _ {i \in 𝒵} X _ {i}w _ {i} = 0$. Refining the subsequent remark that $\widehat{e} _ {i} \ne 0$ for all $i$ can occur under continuous $Y$ (true for non-vertex minimizers, which exist only when the argmin is not a singleton: with an intercept only and $n$ even, every interior point of $[Y _ {(n/2)}, Y _ {(n/2+1)}]$ minimizes and has all $\widehat{e} _ {i} \ne 0$), whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ every basic (vertex) LAD solution has $\vert 𝒵\vert \ge k$ exact zero residuals (and when $Y _ {i} \mid X _ {i}$ is continuous with an intercept in $X _ {i}$ and $n$ odd, $\widehat{e} _ {i} \ne 0$ for all $i$ has probability zero because $\sum _ {i=1}^{n}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i})$ is a sum of $n$ odd ${\pm 1}$ terms and cannot vanish); instead, $\bigl\Vert n^{-1}\sum _ {i=1}^{n}X _ {i}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i})\bigr\Vert = \bigl\Vert n^{-1}\sum _ {i \in 𝒵}X _ {i}w _ {i}\bigr\Vert \le n^{-1}\sum _ {i \in 𝒵}\Vert X _ {i}\Vert$.

**Note.** Subsequent prose defines the LAD residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime}\widehat{\beta}$ and notes the approximate sample first-order condition $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i})\simeq 0$. Section 24.3 Least Absolute Deviations. Source passage: Ch_24/Ch_24.md, lines 110-124; manuscript p. 791-792.

**Note (references).** (1) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (2) Koenker, Roger and Gilbert Bassett (1978): “Regression quantiles,” *Econometrica*, 46, 33-50. · [DOI 10.2307/1913643](https://doi.org/10.2307/1913643)

---

### Definition (24.4 quantile and quantile operator)

**Depends on:** none

**Statement.**
The mean and median are measures of the central tendency of a distribution. A measure of the spread of the distribution is its quantiles. Recall that for $\tau \in[0,1]$ the $\tau^{th}$ quantile $q _ {\tau}$ of $Y$ is defined as the value such that $ℙ\left[Y \leq q _ {\tau}\right]=\tau$. The median is the special case $\tau=0.5$. It will be convenient to define the quantile operator $ℚ _ {\tau}[Y]$ as the solution to the equation

$$
    ℙ\left[Y \leq ℚ _ {\tau}[Y]\right]=\tau .
$$

**Note (addendum).** Mathematical completion: Although the text writes $\tau \in [0, 1]$, at $\tau = 0$ and $\tau = 1$ no finite solution $q _ {\tau} \in ℝ$ to $ℙ[Y \le q _ {\tau}] = \tau$ exists whenever the support of $Y$ is unbounded below or above respectively (e.g., $Y \sim \mathrm{N}(0, 1)$ has $0 \lt F(y) \lt 1$ for all $y \in ℝ$), and even for $\tau \in (0, 1)$ the equation $F(q _ {\tau}) = \tau$ has no solution if $F$ jumps across $\tau$ and an interval of solutions if $F$ is flat at height $\tau$. Restricting to $\tau \in (0, 1)$, the canonical generalized quantile (`hansen_2022_probabilitystatistics :: Definition 11.2`; van der Vaart (1998, Lemma 21.1)) is $ℚ _ {\tau}[Y] := \inf\lbrace y \in ℝ : F(y) \ge \tau\rbrace \in ℝ$, which satisfies the Galois connection $ℚ _ {\tau}[Y] \le y \iff \tau \le F(y)$ and $F(ℚ _ {\tau}[Y]-) \le \tau \le F(ℚ _ {\tau}[Y])$, solves $F(ℚ _ {\tau}[Y]) = \tau$ iff $\tau$ lies in the range of $F$ (automatic when $F$ is continuous), and is the unique solution to $F(q) = \tau$ iff $F(ℚ _ {\tau}[Y]) = \tau \lt F(ℚ _ {\tau}[Y] + \varepsilon)$ for all ${\varepsilon \gt 0}$ ($F(ℚ _ {\tau}[Y] - \varepsilon) \lt \tau$ always holds).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 143-147; manuscript p. 792.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 24.2

**Depends on:** Definition (24.4 quantile and quantile operator)

**Statement.**
**Definition 24.2** The **conditional quantile** of $Y$ given $X=x$ is the value $q _ {\tau}(x)$ such that $ℙ\left[Y \leq q _ {\tau}(x) \mid X=x\right]=\tau$.

**Note (addendum).** Mathematical completion: For $\tau \in (0, 1)$ and a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ on Polish $ℝ$ with conditional CDF $F(y \mid x) := \kappa _ {Y \mid X}(x, (-\infty, y])$, the generalized conditional quantile $q _ {\tau}(x) := \inf\lbrace y \in ℝ : F(y \mid x) \ge \tau\rbrace$ is finite for every $x$ and jointly Borel measurable in $(x, \tau) \in 𝒳 \times (0, 1)$ (since $\lbrace(x, \tau) : q _ {\tau}(x) \le y\rbrace = \lbrace(x, \tau) : F(y \mid x) \ge \tau\rbrace$). It satisfies $F(q _ {\tau}(x)- \mid x) \le \tau \le F(q _ {\tau}(x) \mid x)$, solves $F(q _ {\tau}(x) \mid x) = \tau$ whenever $y \mapsto F(y \mid x)$ is continuous at $q _ {\tau}(x)$, and is the unique solution to $F(q \mid x) = \tau$ iff $F(q _ {\tau}(x) \mid x) = \tau \lt F(q _ {\tau}(x) + \varepsilon \mid x)$ for all ${\varepsilon \gt 0}$ ($F(q _ {\tau}(x) - \varepsilon \mid x) \lt \tau$ always holds).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 161-161; manuscript p. 793.

---

### Definition (24.4 quantile regression function)

**Depends on:** Definition 24.2, Definition (24.4 quantile and quantile operator)

**Statement.**
Given this notation we define the conditional quantile operators $ℚ _ {\tau}[Y \mid X=x]$ and $ℚ _ {\tau}[Y \mid X]$. The function $q _ {\tau}(x)$ is also called the **quantile regression function**.

The conditional quantile function $q _ {\tau}(x)$ can take any shape with respect to $x$. It is monotonically increasing in $\tau$, thus if $\tau _ {1}\lt\tau _ {2}$ then $q _ {\tau _ {1}}(x) \leq q _ {\tau _ {2}}(x)$ for all $x$.

**Note (addendum).** Mathematical completion: To prove monotonicity of $\tau \mapsto q _ {\tau}(x)$ on $(0, 1)$: for $0 \lt \tau _ {1} \lt \tau _ {2} \lt 1$, $\lbrace y \in ℝ : F(y \mid x) \ge \tau _ {2}\rbrace \subset \lbrace y \in ℝ : F(y \mid x) \ge \tau _ {1}\rbrace$, so taking infima yields $q _ {\tau _ {1}}(x) \le q _ {\tau _ {2}}(x)$ for every $x$ (equivalently, under `Definition 24.2`, if $F(q _ {\tau _ {j}}(x) \mid x) = \tau _ {j}$ and $q _ {\tau _ {1}}(x) \gt q _ {\tau _ {2}}(x)$, nondecreasingness of $F(\cdot \mid x)$ gives the contradiction $\tau _ {1} = F(q _ {\tau _ {1}}(x) \mid x) \ge F(q _ {\tau _ {2}}(x) \mid x) = \tau _ {2}$). Note that \"monotonically increasing\" here means *nondecreasing*: strict inequality $q _ {\tau _ {1}}(x) \lt q _ {\tau _ {2}}(x)$ holds whenever $y \mapsto F(y \mid x)$ is continuous (since $q _ {\tau _ {1}}(x) = q _ {\tau _ {2}}(x)$ would force $\tau _ {1} = \tau _ {2}$), whereas an atom of mass $\ge \tau _ {2} - \tau _ {1}$ produces $q _ {\tau _ {1}}(x) = q _ {\tau _ {2}}(x)$.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 163-165; manuscript p. 793.

---

### Result (24.4 monotone equivariance of conditional quantiles)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Regime.** arbitrary joint distribution of (Y_1, X) with uniquely defined conditional quantiles; nondecreasing transformation phi

**Delivers.** equivariance identity Q_tau[phi(Y_1) &#124; X = x] = phi(Q_tau[Y_1 &#124; X = x]) for conditional quantiles

**Statement.**
A useful feature of quantile regression is that it is equivariant to monotone transformations. If $Y _ {2}=$ $\phi\left(Y _ {1}\right)$ where $\phi(y)$ is nondecreasing then $ℚ _ {\tau}\left[Y _ {2} \mid X=x\right]=\phi\left(ℚ _ {\tau}\left[Y _ {1} \mid X=x\right]\right)$. Alternatively, if $q _ {\tau}^{1}(x)$ and $q _ {\tau}^{2}(x)$ are the quantile functions of $Y _ {1}$ and $Y _ {2}$ then $q _ {\tau}^{2}(x)=\phi\left(q _ {\tau}^{1}(x)\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof and exact left-continuity hypothesis): Under the generalized conditional quantile $ℚ _ {\tau}[W \mid X = x] := \inf\lbrace w \in ℝ : ℙ[W \le w \mid X = x] \ge \tau\rbrace$ for $\tau \in (0, 1)$, being nondecreasing alone is *insufficient* without **left-continuity** of $\phi$: for $Y _ {1} \mid X = x \sim \mathrm{Uniform}[0, 1]$, $\tau = 0.5$, and the right-continuous nondecreasing step function $\phi(y) = \mathbb{1}\lbrace y \ge 0.5\rbrace$, we have $\phi(ℚ _ {0.5}[Y _ {1} \mid X = x]) = \phi(0.5) = 1$, whereas $Y _ {2} = \phi(Y _ {1}) \sim \mathrm{Bernoulli}(0.5)$ has $ℚ _ {0.5}[Y _ {2} \mid X = x] = 0 \ne 1$ (moreover, under `Definition 24.2`'s equation $ℙ[Y _ {2} \le q \mid X = x] = \tau$, even continuous flat transformations such as $\phi(y) = \max(y, 0.7)$ create an atom $ℙ[Y _ {2} = 0.7 \mid X = x] = 0.7 \ne 0.5$ so strict monotonicity of $\phi$ on the conditional support is needed). *Proof for nondecreasing left-continuous* $\phi : ℝ \to ℝ$ (`hansen_2022_probabilitystatistics :: Result (11.13 quantile equivariance)`; Koenker (2005, Theorem 2.2)): Fix $\tau \in (0, 1)$, write $ℙ _ {x}(\cdot) := \kappa _ {Y _ {1} \mid X}(x, \cdot)$, and set $q _ {1} := ℚ _ {\tau}[Y _ {1} \mid X = x]$ and $q _ {2} := ℚ _ {\tau}[\phi(Y _ {1}) \mid X = x]$. Since $Y _ {1} \le q _ {1} \implies \phi(Y _ {1}) \le \phi(q _ {1})$, we have $ℙ _ {x}[\phi(Y _ {1}) \le \phi(q _ {1})] \ge ℙ _ {x}[Y _ {1} \le q _ {1}] \ge \tau$, whence $q _ {2} \le \phi(q _ {1})$. Conversely, fix any $z \lt \phi(q _ {1})$ and let $S _ {z} := \lbrace y \in ℝ : \phi(y) \le z\rbrace$. If $S _ {z} = \emptyset$, then $ℙ _ {x}[\phi(Y _ {1}) \le z] = 0 \lt \tau$. If $S _ {z} \ne \emptyset$, monotonicity of $\phi$ implies $y \lt q _ {1}$ for all $y \in S _ {z}$, so $y^{\ast} := \sup S _ {z} \le q _ {1}$ is finite, and left-continuity of $\phi$ at $y^{\ast}$ gives $\phi(y^{\ast}) \le z \lt \phi(q _ {1})$, whence $y^{\ast} \lt q _ {1}$ and $S _ {z} = (-\infty, y^{\ast}]$; therefore $ℙ _ {x}[\phi(Y _ {1}) \le z] = ℙ _ {x}[Y _ {1} \le y^{\ast}] \lt \tau$ by definition of $q _ {1}$. Since $ℙ _ {x}[\phi(Y _ {1}) \le z] \lt \tau$ for all $z \lt \phi(q _ {1})$, $q _ {2} \ge \phi(q _ {1})$, proving $q _ {2} = \phi(q _ {1})$ (for $\phi(y) = \log y$ defined on $(0, \infty)$, require $ℙ[Y _ {1} \gt 0 \mid X = x] = 1$, on which $\log$ is continuous and strictly increasing).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 173-173; manuscript p. 794.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L100-L115)

---

### Definition (24.4 quantile regression model)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Statement.**
We define the **quantile regression model** analogously to the median regression model:

$$
    \begin{aligned}
    Y & =q _ {\tau}(X)+e \cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Note that the error $e = e _ {\tau} := Y - q _ {\tau}(X)$ depends on the quantile index $\tau \in (0, 1)$ (even when the subscript $\tau$ on $e$ is suppressed), requires Borel measurability of $x \mapsto q _ {\tau}(x)$, and satisfies $F _ {e \mid X}(0- \mid X) \le \tau \le F _ {e \mid X}(0 \mid X)$ $P _ {X}$-a.s. (with $ℙ[e \le 0 \mid X] = \tau$ $P _ {X}$-a.s. when $F(\cdot \mid X)$ is continuous at $q _ {\tau}(X){}$) without requiring any finite moment $𝔼\vert Y\vert \lt \infty$; in general $𝔼[e \mid X] \ne 0$ whenever $e \mid X$ is asymmetric or ${\tau \ne 0.5}$.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 176-183; manuscript p. 794.

---

### Definition (24.4 linear quantile regression model)

**Depends on:** Definition (24.4 quantile regression model)

**Statement.**
An important feature of the quantile regression model is that the error $e$ is not centered at zero. Instead it is centered so that its $\tau^{th}$ quantile is zero. This is a normalization but it points out that the meaning of the intercept changes when we move from mean regression to quantile regression and as we move between quantiles. The **linear quantile regression model** is

$$
    \begin{aligned}
    Y & =X^{\prime} \beta _ {\tau}+e  \qquad (24.9)\cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For fixed $\tau \in (0, 1)$, point identification of $\beta _ {\tau} \in ℝ^{k}$ from $ℚ _ {\tau}[Y \mid X] = X^{\prime}\beta _ {\tau}$ ($P _ {X}$-a.s.) requires $P _ {X}$-a.s. uniqueness of the conditional $\tau$-quantile (e.g. $F(\cdot \mid X)$ strictly increasing across $\tau$) and regressor non-collinearity $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \in ℝ^{k} \setminus \lbrace0\rbrace$. Moreover, if (24.9) is posited simultaneously for $\tau _ {1} \lt \tau _ {2}$, quantile monotonicity imposes $X^{\prime}(\beta _ {\tau _ {2}} - \beta _ {\tau _ {1}}) \ge 0$ for $P _ {X}$-a.e. $X$ (so if $X = (1, \widetilde{X}^{\prime})^{\prime}$ and $\mathop{\mathrm{supp}}\nolimits(\widetilde{X}) = ℝ^{k-1}$, all slope subvectors must be constant across $\tau$, restricting slope heterogeneity to models with bounded or cone-supported $\widetilde{X}$).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 185-192; manuscript p. 794.

---

### Definition (24.4 check function)

**Depends on:** none

**Statement.**
Recall that the mean minimizes the squared error loss and the median minimizes the absolute error loss. There is an analog for the quantile. Define the tilted absolute loss function:

$$
    \begin{aligned}
    \rho _ {\tau}(x) & =\left\lbrace\begin{array}{cc}
    -x(1-\tau) & x\lt0 \cr
    x \tau & x \geq 0
    \end{array}\right.  \qquad (24.10)\cr
    & =x(\tau-\mathbb{1}\lbrace x\lt0\rbrace) .
    \end{aligned}
$$

For $\tau=0.5$ this is the scaled absolute loss $\frac{1}{2}\vert x\vert$. For ${\tau\lt0.5}$ the function is tilted to the right. For ${\tau\gt0}$ it is tilted to the left. To visualize, Figure 24.3 displays the functions $\rho _ {\tau}(x)$ for $\tau=0.5$ and $\tau=0.2$. The latter function is a tilted version of the former. The function $\rho _ {\tau}(x)$ has come to be known as the **check function** because it resembles a check mark (✓).

Let $\psi _ {\tau}(x)=\frac{d}{d x} \rho _ {\tau}(x)=\tau-\mathbb{1}\lbrace x\lt0\rbrace$ for $x \neq 0$.

**Note (printed slip).** The paragraph following (24.10) prints "For ${\tau\gt0}$ it is tilted to the left"; read "For ${\tau\gt0.5}$ it is tilted to the left".

**Note (addendum).** Mathematical completion: Equivalently, $\rho _ {\tau}(x) = \frac{1}{2}\vert x\vert + (\tau - \frac{1}{2})x = \max((\tau - 1)x, \tau x) = \tau\max(x, 0) + (1 - \tau)\max(-x, 0)$, which for $\tau \in (0, 1)$ satisfies the coercivity and global Lipschitz bounds $\min(\tau, 1 - \tau)\vert x\vert \le \rho _ {\tau}(x) \le \max(\tau, 1 - \tau)\vert x\vert$ and $\vert\rho _ {\tau}(x _ {1}) - \rho _ {\tau}(x _ {2})\vert \le \max(\tau, 1 - \tau)\vert x _ {1} - x _ {2}\vert$ for all $x, x _ {1}, x _ {2} \in ℝ$, and is convex on $ℝ$ as the pointwise maximum of two linear functions. At the kink $x = 0$, $\rho _ {\tau}$ has left derivative $\tau - 1$, right derivative $\tau$, and convex subdifferential $\partial\rho _ {\tau}(0) = [\tau - 1, \tau]$; in `Theorem 24.4` and Section 24.8, $\psi _ {\tau}(x) = \tau - \mathbb{1}\lbrace x \lt 0\rbrace$ is extended to $x = 0$ by setting $\psi _ {\tau}(0) = \tau \in \partial\rho _ {\tau}(0)$, yielding a right-continuous nondecreasing step function on $ℝ$ with total variation ${1}$ and $\vert\psi _ {\tau}(x)\vert \le \max(\tau, 1 - \tau) \lt 1$.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 194-208; manuscript p. 794.

---

### Theorem 24.2

**Depends on:** Definition (24.4 quantile and quantile operator), Definition 24.2, Definition (24.4 quantile regression model), Definition (24.4 linear quantile regression model), Definition (24.4 check function)

**Regime.** continuous unconditional distribution of Y or conditional distribution F(y &#124; x) continuous in y; E&#124;Y&#124; < infty for check-loss minimization; linear conditional quantile Q_tau[Y &#124; X] = X'beta for (24.15)

**Delivers.** zero-expected-score characterizations and check-loss minimization representations of the unconditional quantile, conditional quantile function, and linear quantile regression coefficient

**Statement.**
**Theorem 24.2** Assume $Y$ is continuously distributed. Then the quantile $q _ {\tau}$ satisfies

$$
    𝔼\left[\psi _ {\tau}\left(Y-q _ {\tau}\right)\right]=0 . \qquad (24.11)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ it satisfies

$$
    q _ {\tau}=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}(Y-\theta)\right] . \qquad (24.12)
$$

If the conditional distribution $F(y \mid x)$ of $Y$ given $X=x$ is continuous in $y$ the conditional quantile error $e=Y-q _ {\tau}(X)$ satisfies

$$
    𝔼\left[\psi _ {\tau}(e) \mid X\right]=0 . \qquad (24.13)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ the conditional quantile function satisfies

$$
    q _ {\tau}(x)=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}(Y-\theta) \mid X=x\right] . \qquad (24.14)
$$

If ( $Y, X$ ) satisfy the linear quantile regression model (24.9) and $𝔼\vert Y\vert\lt\infty$ then the coefficient $\beta$ satisfies

$$
    \beta=\underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} b\right)\right] . \qquad (24.15)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta _ {\tau}+e  \qquad (24.9)\cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

**Proof.**
Since $ℙ\left[Y=q _ {\tau}\right]=0$,

$$
    𝔼\left[\psi _ {\tau}\left(Y-q _ {\tau}\right)\right]=\tau-ℙ\left[Y\lt q _ {\tau}\right]=0
$$

which is (24.11).

Exchanging integration and differentiation

$$
    \frac{d}{d \theta} 𝔼\left[\rho _ {\tau}(Y-\theta)\right]=𝔼\left[\psi _ {\tau}(Y-\theta)\right]=0,
$$

the final equality at $\theta=q _ {\tau}$ by (24.11). This is the first order condition for an optimum. Since $𝔼\left[\psi _ {\tau}(Y-\theta)\right]=$ $\tau-ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second order condition shows that $q _ {\tau}$ is the unique minimizer. This is (24.12).

(24.13) and (24.14) follow by similar arguments using the conditional distribution. (24.15) follows from (24.14) under the assumption that $ℚ _ {\tau}[Y \mid X]=X^{\prime} \beta$.

**Note (printed slip).** In the proof of (24.12), the display prints $\text{"}\frac{d}{d \theta}𝔼[\rho _ {\tau}(Y-\theta)]=𝔼[\psi _ {\tau}(Y-\theta)]$", omitting the chain-rule minus sign (contrast the proof of Theorem 24.3, which includes the minus sign).

**Note (addendum).** The proof argues that because $𝔼[\psi _ {\tau}(Y-\theta)]=\tau-ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second-order condition makes $q _ {\tau}$ the unique minimizer. Because the derivative of $𝔼[\rho _ {\tau}(Y-\theta)]$ has the opposite sign, a decreasing first derivative would correspond to a maximizer rather than a minimizer.

**Note (addendum).** Mathematical completion (complete directional-derivative proof for general CDFs and uniqueness conditions): Fix $\tau \in (0, 1)$ (at ${\tau \in \lbrace0, 1\rbrace}$, minimizers of $𝔼[\rho _ {\tau}(Y - \theta)]$ are unbounded rays or fail to exist). (1) *General distribution derivation of (24.12)*: Assume $𝔼\vert Y\vert \lt \infty$ (without requiring $F$ to be continuous). Since $0 \le \rho _ {\tau}(Y - q) \le \max(\tau, 1 - \tau)(\vert Y\vert + \vert q\vert) \in L^{1}$, $R(q) := 𝔼[\rho _ {\tau}(Y - q)]$ is finite and convex on $ℝ$. For $h \gt 0$, $\left\vert\frac{\rho _ {\tau}(Y - (q + h)) - \rho _ {\tau}(Y - q)}{h}\right\vert \le 1$; if $Y \gt q$, for $0 \lt h \lt Y - q$ the quotient equals $-\tau$, whereas if $Y \le q$, for all $h \gt 0$ we have $Y - q - h \lt 0$ and the quotient equals $1 - \tau$, so pointwise $\frac{\rho _ {\tau}(Y - (q + h)) - \rho _ {\tau}(Y - q)}{h} \to (1 - \tau)\mathbb{1}\lbrace Y \le q\rbrace - \tau\mathbb{1}\lbrace Y \gt q\rbrace = \mathbb{1}\lbrace Y \le q\rbrace - \tau$ as $h \downarrow 0$. Symmetrically, $\frac{\rho _ {\tau}(Y - q) - \rho _ {\tau}(Y - (q - h))}{h} \to (1 - \tau)\mathbb{1}\lbrace Y \lt q\rbrace - \tau\mathbb{1}\lbrace Y \ge q\rbrace = \mathbb{1}\lbrace Y \lt q\rbrace - \tau$ as $h \downarrow 0$ with bound ${\le 1}$. By Lebesgue's Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`), $R _ {+}^{\prime}(q) = F(q) - \tau$ and $R _ {-}^{\prime}(q) = F(q-) - \tau$. By convexity of $R$, $q^{\ast} \in \mathop{\mathrm{argmin}}\nolimits _ {q \in ℝ} R(q) \iff R _ {-}^{\prime}(q^{\ast}) \le 0 \le R _ {+}^{\prime}(q^{\ast}) \iff F(q^{\ast}-) \le \tau \le F(q^{\ast})$ (Koenker (2005, Section 1.3); van der Vaart (1998, Example 5.4)), so $\mathop{\mathrm{argmin}}\nolimits _ {q \in ℝ} R(q) = [q(\tau), q^{+}(\tau)]$, and $q^{\ast} = q _ {\tau}$ is the *unique* minimizer if and only if $F$ is strictly increasing across $\tau$, i.e. $F(q _ {\tau} - \varepsilon) \lt \tau \lt F(q _ {\tau} + \varepsilon)$ for every ${\varepsilon \gt 0}$ (mere continuity of $F$ does not exclude a flat plateau $F \equiv \tau$ on $[a, b]$ with $a \lt b$; when $F$ is continuous at $q$, $R^{\prime}(q) = F(q) - \tau = -𝔼[\psi _ {\tau}(Y - q)]$ is continuous and nondecreasing, correcting the printed sign slip). (2) *Conditional and linear parts (24.13)–(24.15)*: Applying the unconditional result to a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ under $𝔼\vert Y\vert \lt \infty$ yields (24.13) $P _ {X}$-a.s. when $ℙ[Y = q _ {\tau}(X) \mid X] = 0$ a.s. and (24.14) with unique conditional minimizer iff $F(q _ {\tau}(x) - \varepsilon \mid x) \lt \tau \lt F(q _ {\tau}(x) + \varepsilon \mid x)$ (${\forall \varepsilon \gt 0}$). For (24.15), finite-valuedness of $𝔼[\rho _ {\tau}(Y - X^{\prime}b)]$ on $ℝ^{k}$ additionally requires $𝔼\Vert X\Vert \lt \infty$; under $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert X\Vert \lt \infty$, `Theorem 2.1` and (24.14) give $𝔼[\rho _ {\tau}(Y - X^{\prime}b)] = 𝔼[𝔼[\rho _ {\tau}(Y - X^{\prime}b) \mid X]] \ge 𝔼[\rho _ {\tau}(Y - X^{\prime}\beta _ {\tau})]$, with unique minimizer $\beta _ {\tau}$ when $F(\cdot \mid X)$ is strictly increasing across $\tau$ $P _ {X}$-a.s. (e.g. $f _ {e \mid X}(0 \mid X) \gt 0$ a.s.) and $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \ne 0$ (implied by $𝔼[XX^{\prime}] \gt 0$).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 214-242; proof lines 654-670; manuscript p. 795.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L514-L531). Also: [`theorem_24_2`](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L368-L405)

---

[Next part](part_02.md)
