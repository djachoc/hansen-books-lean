[Econometrics: records](../README.md) / [`ch02`](../ch02.md) / part 2 of 4

### Definition 2.1

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
**Definition 2.1** If $𝔼\left[Y^{2}\right]\lt\infty$, the **conditional variance** of $Y$ given $X=x$ is

$$
    \sigma^{2}(x)=\mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[(Y-𝔼[Y \mid X=x])^{2} \mid X=x\right] .
$$

The conditional variance treated as a random variable is $\mathop{\mathrm{var}}\nolimits[Y \mid X]=\sigma^{2}(X)$.

**Note (addendum).** Mathematical completion: Under $𝔼[Y^{2}] \lt \infty$, `Result (Lyapunov's Inequality B.35)` gives $𝔼\vert Y\vert \lt \infty$, so $m(X) = 𝔼[Y \mid X] \in L^{2}(ℙ)$ (`Result (Conditional Expectation Inequality B.29)`) and $(Y - m(X))^{2} \in L^{1}(ℙ)$ (`Theorem 2.5`). Applying `Theorem 2.13` to the integrable random variable $(Y - m(X))^{2} \ge 0$ defines $\sigma^{2}(X) = \mathop{\mathrm{var}}\nolimits[Y \mid X] := 𝔼[(Y - m(X))^{2} \mid X] \in L^{1}(ℙ)$ uniquely up to $ℙ$-null sets (with $\sigma^{2}(X) \ge 0$ $ℙ$-a.s. by conditional monotonicity; Davidson (1994, Lemma 10.13)), and `Theorem 2.3` yields the companion moment formula $\mathop{\mathrm{var}}\nolimits[Y \mid X] = 𝔼[Y^{2} \mid X] - (𝔼[Y \mid X])^{2}$ $ℙ$-a.s. (`hansen_2022_probabilitystatistics :: Result (4.16 conditional variance in terms of conditional moments)`).

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 554-560; manuscript p. 26.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition 2.2

**Depends on:** Definition (2.8 CEF error), Definition 2.1

**Statement.**
**Definition 2.2** If $𝔼\left[e^{2}\right]\lt\infty$, the **conditional variance** of the regression error $e$ given $X=x$ is

$$
    \sigma^{2}(x)=\mathop{\mathrm{var}}\nolimits[e \mid X=x]=𝔼\left[e^{2} \mid X=x\right] .
$$

The conditional variance of $e$ treated as a random variable is $\mathop{\mathrm{var}}\nolimits[e \mid X]=\sigma^{2}(X)$.

**Note (addendum).** Mathematical completion: Implicitly requires $𝔼\vert Y\vert \lt \infty$ (so that $m(X) = 𝔼[Y \mid X]$ and $e = Y - m(X)$ exist and satisfy $𝔼[e \mid X] = 0$ $ℙ$-a.s. by `Theorem 2.4` part 1) in addition to $𝔼[e^{2}] \lt \infty$; under both conditions, $e^{2} \in L^{1}(ℙ)$, so `Theorem 2.13` defines $\sigma^{2}(X) = 𝔼[e^{2} \mid X] \in L^{1}(ℙ)$ ($ℙ$-a.s. nonnegative) and $\mathop{\mathrm{var}}\nolimits[e \mid X] = 𝔼[(e - 𝔼[e \mid X])^{2} \mid X] = 𝔼[e^{2} \mid X] = \mathop{\mathrm{var}}\nolimits[Y \mid X]$ $ℙ$-almost surely.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 566-572; manuscript p. 26.

---

### Definition (2.12 conditional standard deviation)

**Depends on:** Definition 2.1

**Statement.**
The variance of $Y$ is in a different unit of measurement than $Y$. To convert the variance to the same unit of measure we define the **conditional standard deviation** as its square root $\sigma(x)=\sqrt{\sigma^{2}(x)}$.

**Note (addendum).** Mathematical completion: Because $\sigma^{2}(x) = 𝔼[e^{2} \mid X = x]$ is determined only $ℙ _ {X}$-almost everywhere (`Theorem 2.13`), select a nonnegative Borel representative $\tilde{\sigma}^{2}(x) := \max(\sigma^{2}(x), 0) \ge 0$ on $ℝ^{k}$ (agreeing with $\sigma^{2}(x)$ $ℙ _ {X}$-a.e. since $ℙ[\sigma^{2}(X) \lt 0] = 0$) so that $\sigma(x) = \sqrt{\tilde{\sigma}^{2}(x)} \in [0, \infty)$ is real-valued and Borel-measurable everywhere on $ℝ^{k}$, with $\sigma(X) \in L^{2}(ℙ)$.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 576-576; manuscript p. 26.

---

### Theorem 2.8

**Depends on:** Definition 2.1, hansen_2022_probabilitystatistics :: Theorem 4.14

**Regime.** Population conditional and unconditional variances with finite second moment of Y.

**Delivers.** Decomposition of total variance into expected conditional variance and variance of the conditional mean.

**Statement.**
**Theorem 2.8** If $𝔼\left[Y^{2}\right]\lt\infty$ then

$$
    \mathop{\mathrm{var}}\nolimits[Y]=𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]+\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] .
$$

**Proof.** Not proved in source. The book says: "See Theorem 4.14 of Probability and Statistics for Economists."

**Note (addendum).** Mathematical completion (omitted measure-theoretic proof of Law of Total Variance): Assume $Y \in L^{2}(\Omega, ℱ, ℙ)$ ($𝔼[Y^{2}] \lt \infty$) and let $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$ be any measurable random vector (discrete, continuous, mixed, or singular; cf. `hansen_2022_probabilitystatistics :: Theorem 4.14`). Note that $𝔼[Y^{2}] \lt \infty$ is essential to avoid undefined moments (e.g., $Y \sim \mathrm{Cauchy}(0, 1){}$). *Self-contained proof*: By `Result (Lyapunov's Inequality B.35)`, $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$, so $\mu := 𝔼[Y] \in ℝ$ and $m(X) := 𝔼[Y \mid X] \in L^{1}(ℙ)$ exist (`Theorem 2.13`) with $𝔼[m(X)] = \mu$ (`Theorem 2.1`). By `Result (Conditional Expectation Inequality B.29)` at $r = 2$, $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$, and by `Theorem 2.5`, $e := Y - m(X)$ satisfies $𝔼[e^{2}] \lt \infty$. Decompose $Y - \mu = (m(X) - \mu) + e$. Because $h(X) := m(X) - \mu \in L^{2}(ℙ)$ is Borel-measurable in $X$ and `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\vert(m(X) - \mu)e\vert \le (𝔼[(m(X) - \mu)^{2}])^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$, `Theorem 2.4` part 4 yields $𝔼[(m(X) - \mu)e] = 0$. Expanding the square by linearity gives $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[(Y - \mu)^{2}] = 𝔼[(m(X) - \mu)^{2}] + 2𝔼[(m(X) - \mu)e] + 𝔼[e^{2}] = \mathop{\mathrm{var}}\nolimits[m(X)] + 𝔼[e^{2}]$. Finally, since $e^{2} = (Y - m(X))^{2} \in L^{1}(ℙ)$, applying `Definition 2.1` and `Theorem 2.1` to $e^{2}$ gives $𝔼[e^{2}] = 𝔼[𝔼[(Y - m(X))^{2} \mid X]] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]$, establishing $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 582-586; manuscript p. 26.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L417-L426)

---

### Result (2.12 average conditional error variance)

**Depends on:** Definition 2.2, Definition (2.10 regression variance), Theorem 2.1

**Regime.** Population regression error with zero conditional mean and finite second moment.

**Delivers.** Unconditional error variance as the mean of the conditional variance.

**Statement.**
That is, the unconditional error variance is the average conditional variance.

**Proof.**
The regression error has a conditional mean of zero, so its unconditional error variance equals the expected conditional variance, or equivalently can be found by the law of iterated expectations.

$$
    \sigma^{2}=𝔼\left[e^{2}\right]=𝔼\left[𝔼\left[e^{2} \mid X\right]\right]=𝔼\left[\sigma^{2}(X)\right] .
$$

**Note (addendum).** Mathematical completion: Assumes $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$ (both of which hold under $𝔼[Y^{2}] \lt \infty$ by `Theorem 2.5`; note the converse subtlety that $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$ do not imply $𝔼[Y^{2}] \lt \infty$ when $𝔼[m(X)^{2}] = \infty$, e.g., $Y = X$ with $𝔼\vert X\vert \lt \infty$ and $𝔼[X^{2}] = \infty$ gives $e \equiv 0$ and $\sigma^{2} = 0 \lt \infty$). Under $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$, `Theorem 2.4` part 2 gives $𝔼[e] = 0$ so $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[e] = 𝔼[e^{2}]$, and applying `Theorem 2.1` to $e^{2} \in L^{1}(ℙ)$ yields $\sigma^{2} = 𝔼[𝔼[e^{2} \mid X]] = 𝔼[\sigma^{2}(X)]$.

**Note.** The preceding paragraph applies iterated expectations to the squared CEF error. Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 597-597; proof lines 591-595; manuscript p. 27.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L428-L442). Also: [`result_2_12_average_conditional_error_variance_of_memLp_error`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L886-L899)

---

### Definition (2.12 rescaled error)

**Depends on:** Definition (2.8 CEF error), Definition (2.12 conditional standard deviation)

**Statement.**
Given the conditional variance we can define a rescaled error

$$
    u=\frac{e}{\sigma(X)} . \qquad (2.11)
$$

**Note (addendum).** Mathematical completion: Defining $u = e/\sigma(X)$ requires strict positivity $\sigma(X) \gt 0$ $ℙ$-almost surely (i.e., $ℙ[\sigma^{2}(X) = 0] = 0$) in addition to $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$. On the $\sigma(X)$-measurable event $A _ {0} := \lbrace\sigma(X) = 0\rbrace$, `Theorem 2.13` gives $𝔼[\mathbb{1} _ {A _ {0}}e^{2}] = 𝔼[\mathbb{1} _ {A _ {0}}\sigma^{2}(X)] = 0$, forcing $e = 0$ $ℙ$-a.s. on $A _ {0}$ so $e/\sigma(X)$ takes the indeterminate form ${0}/0$ whenever $ℙ[A _ {0}] \gt 0$.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 599-603; manuscript p. 27.

---

### Result (2.12 moments of the rescaled error)

**Depends on:** Definition (2.12 rescaled error), Definition 2.2, Theorem 2.4, Theorem 2.3

**Regime.** Population regression with a conditional second moment and rescaling by its conditional standard deviation.

**Delivers.** The rescaled error has conditional mean zero and conditional variance one.

**Statement.**
Thus $u$ has a conditional expectation of zero and a conditional variance of 1.

**Proof.**
We calculate that since $\sigma(X)$ is a function of $X$

$$
    𝔼[u \mid X]=𝔼\left[\left.\frac{e}{\sigma(X)} \right\rvert\thinspace X\right]=\frac{1}{\sigma(X)} 𝔼[e \mid X]=0
$$

and

$$
    \mathop{\mathrm{var}}\nolimits[u \mid X]=𝔼\left[u^{2} \mid X\right]=𝔼\left[\left.\frac{e^{2}}{\sigma^{2}(X)} \right\rvert\thinspace X\right]=\frac{1}{\sigma^{2}(X)} 𝔼\left[e^{2} \mid X\right]=\frac{\sigma^{2}(X)}{\sigma^{2}(X)}=1 .
$$

**Note (addendum).** Mathematical completion (positivity hypothesis and $L^{2}$-integrability proof before invoking `Theorem 2.3`): Both conditional moment identities hold $ℙ$-almost surely and require $𝔼\vert Y\vert \lt \infty$, $𝔼[e^{2}] \lt \infty$, *and* strict conditional variance positivity $\sigma(X) \gt 0$ $ℙ$-almost surely (counterexample: if $Y = X$ so $e \equiv 0$ and $\sigma(X) \equiv 0$, $u = e/\sigma(X)$ is ${0}/0$, and even setting $u := 0$ gives $\mathop{\mathrm{var}}\nolimits[u \mid X] = 0 \ne 1$). Moreover, pulling $\sigma(X)^{-1}$ and $\sigma^{2}(X)^{-1}$ outside $𝔼[\cdot \mid X]$ via the Conditioning Theorem (`Theorem 2.3`) requires *first* proving $u \in L^{1}(ℙ)$ and $u^{2} \in L^{1}(ℙ)$, since $\sigma(X)^{-1}$ can be unbounded near ${0}$! To prove $u \in L^{2}(ℙ) \subset L^{1}(ℙ)$ rigorously: for each integer $n \ge 1$, define the bounded $\sigma(X)$-measurable weight $w _ {n}(X) := (\sigma^{2}(X) + n^{-1})^{-1} \in (0, n]$. Because $w _ {n}(X)e^{2} \le ne^{2} \in L^{1}(ℙ)$, `Theorem 2.3` applies legitimately to $(e^{2}, w _ {n}(X))$ and gives $𝔼[w _ {n}(X)e^{2}] = 𝔼[w _ {n}(X)𝔼[e^{2} \mid X]] = 𝔼[\sigma^{2}(X)/(\sigma^{2}(X) + n^{-1})] \le 1$. Since $\sigma^{2}(X) \gt 0$ $ℙ$-a.s., $0 \le w _ {n}(X)e^{2} \uparrow e^{2}/\sigma^{2}(X) = u^{2}$ and $\sigma^{2}(X)/(\sigma^{2}(X) + n^{-1}) \uparrow 1$ $ℙ$-a.s. as $n \to \infty$, so the Monotone Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.25`) yields $𝔼[u^{2}] = 1 \lt \infty$ and (`Result (Lyapunov's Inequality B.35)`) $𝔼\vert u\vert \le (𝔼[u^{2}])^{1/2} = 1 \lt \infty$. With $u \in L^{1}(ℙ)$ and $u^{2} \in L^{1}(ℙ)$ established, `Theorem 2.3` and `Theorem 2.4` part 1 legitimately give $𝔼[u \mid X] = \sigma(X)^{-1}𝔼[e \mid X] = 0$ $ℙ$-a.s. and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 𝔼[u^{2} \mid X] = \sigma^{2}(X)^{-1}𝔼[e^{2} \mid X] = 1$ $ℙ$-a.s.

**Note.** Section 2.12 calculates both conditional moments just before summarizing them. Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 617-617; proof lines 605-615; manuscript p. 27.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L444-L586). Also: [`result_2_12_moments_rescaled_error_of_memLp_error`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L901-L953), [`result_2_12_moments_rescaled_error_memLp`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L955-L993)

---

### Result (2.12 mean-variance representation)

**Depends on:** Definition (2.8 CEF error), Definition (2.12 rescaled error)

**Regime.** Population CEF model with the rescaled error of Eq. 2.11.

**Delivers.** An additive representation with a conditional standard deviation multiplying the rescaled error.

**Statement.**

$$
    Y=m(X)+\sigma(X) u .
$$

This is an alternative (mean-variance) representation of the CEF equation.

**Referenced equations:**

$$
    u=\frac{e}{\sigma(X)} . \qquad (2.11)
$$

$$
    Y=m(X)+e . \qquad (2.9)
$$

**Proof.**
Notice that (2.11) can be rewritten as

$$
    e=\sigma(X) u .
$$

and substituting this for $e$ in the CEF equation (2.9), we find that

$$
    Y=m(X)+\sigma(X) u .
$$

**Note (addendum).** Mathematical completion: Under $𝔼\vert Y\vert \lt \infty$, $𝔼[e^{2}] \lt \infty$, and $\sigma(X) \gt 0$ $ℙ$-almost surely, $u = e/\sigma(X)$ satisfies $e = \sigma(X)u$ and $Y = m(X) + \sigma(X)u$ $ℙ$-almost surely with $𝔼[u \mid X] = 0$ and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 1$ $ℙ$-a.s. (even when $ℙ[\sigma(X) = 0] \gt 0$, since $e = 0$ $ℙ$-a.s. on $\lbrace\sigma(X) = 0\rbrace$, setting $u := (e/\sigma(X))\mathbb{1}\lbrace\sigma(X) \gt 0\rbrace + \zeta\thinspace\mathbb{1}\lbrace\sigma(X) = 0\rbrace$ for an independent $\zeta \sim \mathrm{N}(0, 1)$ on an enlarged probability space preserves $Y = m(X) + \sigma(X)u$, $𝔼[u \mid X] = 0$, and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 1$ $ℙ$-a.s.). Note that this representation is a purely moment-based identity, *not* a location-scale independence model: $𝔼[u \mid X] = 0$ and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 1$ do not imply $u {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$ (for instance, if $u \mid X = x$ is Rademacher ${\pm 1}$ for $x \lt 0$ and $\mathrm{N}(0, 1)$ for $x \ge 0$, $𝔼[u^{4} \mid X = x] = 1 + 2\mathbb{1}\lbrace x \ge 0\rbrace$ still depends on $X$).

**Note.** Section 2.12 rewrites the rescaling and substitutes it in the CEF equation. Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 627-631; proof lines 619-629; manuscript p. 27.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L997-L1043). Also: [`result_2_12_mean_variance_representation`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L588-L608)

---

### Definition 2.3

**Depends on:** Definition 2.2

**Statement.**
**Definition 2.3** The error is **homoskedastic** if $\sigma^{2}(x)=\sigma^{2}$ does not depend on $x$.

**Note (addendum).** Mathematical completion: Because $\sigma^{2}(x) = 𝔼[e^{2} \mid X = x]$ is uniquely defined only $ℙ _ {X}$-almost everywhere (`Theorem 2.13`, assuming $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$), in measure-theoretic econometrics the error $e$ is *homoskedastic* if and only if there exists a constant $\sigma^{2} \in [0, \infty)$ such that $\mathop{\mathrm{var}}\nolimits[e \mid X] = \sigma^{2}$ $ℙ$-almost surely—equivalently $\sigma^{2}(x) = \sigma^{2}$ for $ℙ _ {X}$-almost every $x \in ℝ^{k}$ (where `Result (2.12 average conditional error variance)` forces that constant to equal $𝔼[e^{2}]$).

**Note.** Section 2.13 Homoskedasticity and Heteroskedasticity. Source passage: Ch_02/Ch_02.md, lines 645-645; manuscript p. 28.

---

### Definition 2.4

**Depends on:** Definition 2.2

**Statement.**
**Definition 2.4** The error is **heteroskedastic** if $\sigma^{2}(x)$ depends on $x$.

**Note (addendum).** Mathematical completion: Assuming $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$, heteroskedasticity is the exact measure-theoretic negation of `Definition 2.3`: $e$ is *heteroskedastic* if and only if $\mathop{\mathrm{var}}\nolimits[e \mid X] = \sigma^{2}(X)$ is not $ℙ$-almost surely constant, i.e., $ℙ[\sigma^{2}(X) = c] \lt 1$ for every $c \in [0, \infty)$ (equivalently $ℙ[\sigma^{2}(X) \ne 𝔼[e^{2}]] \gt 0$, so altering a constant $\sigma^{2}(x)$ on a $ℙ _ {X}$-null set does not induce heteroskedasticity).

**Note.** Section 2.13 Homoskedasticity and Heteroskedasticity. Source passage: Ch_02/Ch_02.md, lines 649-649; manuscript p. 28.

---

### Definition (2.14 regression derivative)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
One way to interpret the CEF $m(x)=𝔼[Y \mid X=x]$ is in terms of how marginal changes in the regressors $X$ imply changes in the conditional expectation of the response variable $Y$. It is typical to consider marginal changes in a single regressor, say $X _ {1}$, holding the remainder fixed. When a regressor $X _ {1}$ is continuously distributed, we define the marginal effect of a change in $X _ {1}$, holding the variables $X _ {2}, \ldots, X _ {k}$ fixed, as the partial derivative of the CEF

$$
    \frac{\partial}{\partial x _ {1}} m\left(x _ {1}, \ldots, x _ {k}\right) .
$$

When $X _ {1}$ is discrete we define the marginal effect as a discrete difference. For example, if $X _ {1}$ is binary, then the marginal effect of $X _ {1}$ on the CEF is

$$
    m\left(1, x _ {2}, \ldots, x _ {k}\right)-m\left(0, x _ {2}, \ldots, x _ {k}\right) .
$$

We can unify the continuous and discrete cases with the notation

$$
    \nabla _ {1} m(x)=\left\lbrace\begin{array}{cl}
    \frac{\partial}{\partial x _ {1}} m\left(x _ {1}, \ldots, x _ {k}\right), & \text { if } X _ {1} \text { is continuous } \cr
    m\left(1, x _ {2}, \ldots, x _ {k}\right)-m\left(0, x _ {2}, \ldots, x _ {k}\right), & \text { if } X _ {1} \text { is binary. }
    \end{array}\right.
$$

Collecting the $k$ effects into one $k \times 1$ vector, we define the **regression derivative** with respect to $X$ :

$$
    \nabla m(x)=\left[\begin{array}{c}
    \nabla _ {1} m(x) \cr
    \nabla _ {2} m(x) \cr
    \vdots \cr
    \nabla _ {k} m(x)
    \end{array}\right] .
$$

When all elements of $X$ are continuous, then we have the simplification $\nabla m(x)=\frac{\partial}{\partial x} m(x)$, the vector of partial derivatives.

There are two important points to remember concerning our definition of the regression derivative.

First, the effect of each variable is calculated holding the other variables constant. This is the **ceteris paribus** concept commonly used in economics. But in the case of a regression derivative, the conditional expectation does not literally hold *all else* constant. It only holds constant the variables included in the conditional expectation. This means that the regression derivative depends on which regressors are included.

Second, the regression derivative is the change in the conditional expectation of $Y$, not the change in the actual value of $Y$ for an individual. It is tempting to think of the regression derivative as the change in the actual value of $Y$, but this is not a correct interpretation. The regression derivative $\nabla m(x)$ is the change in the actual value of $Y$ only if the error $e$ is unaffected by the change in the regressor $X$. We return to a discussion of causal effects in Section 2.30.

**Note (addendum).** Mathematical completion: Because $m(x) = 𝔼[Y \mid X = x]$ is identified only $ℙ _ {X}$-almost everywhere (`Theorem 2.14`), pointwise partial derivatives $\frac{\partial}{\partial x _ {j}}m(x)$ are *not* invariant to $ℙ _ {X}$-null modifications (e.g., adding $\mathbb{1} _ {ℚ}(x _ {1})$ to a smooth $m(x)$ when $X _ {1}$ has a Lebesgue density leaves $m(X)$ unchanged $ℙ$-a.s. while destroying differentiability everywhere). Well-posedness of $\nabla _ {j} m(x)$ therefore requires: (1) for continuous $X _ {j}$, selecting the unique version of $m$ continuous on an open neighborhood of $x$ in $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ (unique on $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ whenever one exists) and assuming $m$ is partially differentiable with respect to $x _ {j}$ at $x$; (2) for binary $X _ {j} \in \lbrace0, 1\rbrace$, covariate-slice overlap so both $(x _ {1}, \ldots, 1, \ldots, x _ {k})$ and $(x _ {1}, \ldots, 0, \ldots, x _ {k})$ lie in $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$; and (3) functional independence across coordinates (excluding deterministic nonlinear transformations such as $X _ {2} = X _ {1}^{2}$ in Section 2.16 and constant coordinates $X _ {k} \equiv 1$ in Section 2.15).

**Note.** Section 2.14 Regression Derivative. Source passage: Ch_02/Ch_02.md, lines 665-697, 699-701, 704-704; manuscript p. 29.

---

### Definition (2.15 augmented regressor vector)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
An important special case is when the CEF $m(x)=𝔼[Y \mid X=x]$ is linear in $x$. In this case we can write the mean equation as

$$
    m(x)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+\cdots+x _ {k} \beta _ {k}+\beta _ {k+1} .
$$

Notationally it is convenient to write this as a simple function of the vector $x$. An easy way to do so is to augment the regressor vector $X$ by listing the number "1" as an element. We call this the "constant" and the corresponding coefficient is called the "intercept". Equivalently, specify that the final element ${ }^{9}$ of the vector $x$ is $x _ {k}=1$. Thus (2.4) has been redefined as the $k \times 1$ vector

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k-1} \cr
    1
    \end{array}\right) . \qquad (2.12)
$$

**Referenced equations:**

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k}
    \end{array}\right) . \qquad (2.4)
$$

**Note.** Footnote 9 says that the constant may occupy any position. Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 708-724; manuscript p. 30.

---

### Definition (2.15 linear CEF model)

**Depends on:** Definition (2.15 augmented regressor vector), Definition (2.8 CEF error)

**Statement.**
With this redefinition, the CEF is

$$
    m(x)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+\cdots+\beta _ {k}=x^{\prime} \beta \qquad (2.13)
$$

where

$$
    \beta=\left(\begin{array}{c}
    \beta _ {1} \cr
    \vdots \cr
    \beta _ {k}
    \end{array}\right)
$$

is a $k \times 1$ coefficient vector. This is the **linear CEF model**. It is also often called the **linear regression model**, or the regression of $Y$ on $X$.

**Linear CEF Model**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formally, on $(\Omega, ℱ, ℙ)$ with $𝔼\vert Y\vert \lt \infty$, the linear CEF model asserts the existence of $\beta \in ℝ^{k}$ such that $𝔼[Y \mid X] = X^{\prime}\beta$ $ℙ$-almost surely (equivalently $Y = X^{\prime}\beta + e$ with $𝔼\vert e\vert \lt \infty$ and $𝔼[e \mid X] = 0$ $ℙ$-a.s.). Under $𝔼\vert Y\vert \lt \infty$ alone, $\beta \in ℝ^{k}$ is uniquely identified if and only if no non-zero $c \in ℝ^{k}$ satisfies $c^{\prime}X = 0$ $ℙ$-almost surely (even without finite second moments of $X$, whereas adding `Assumption 2.1` yields the closed-form representation $\beta = (𝔼[XX^{\prime}])^{-1}𝔼[XY]$).

**Note.** Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 726-742, 746-753; manuscript p. 30.

---

### Result (2.15 regression derivative of a linear CEF)

**Depends on:** Definition (2.15 linear CEF model), Definition (2.14 regression derivative)

**Regime.** Population conditional mean linear in its regressors. No additional moment condition stated.

**Delivers.** Marginal effects identified with the corresponding linear CEF coefficients.

**Statement.**
In the linear CEF model the regression derivative is simply the coefficient vector. That is $\nabla m(x)=\beta$. This is one of the appealing features of the linear CEF model. The coefficients have simple and natural interpretations as the marginal effects of changing one variable, holding the others constant.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof and intercept/transformation qualifications): Suppose $m(x) = x^{\prime}\beta = \sum _ {j=1}^{k} x _ {j}\beta _ {j}$ on $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X}) \subseteq ℝ^{k}$ where the coordinates of $X$ are functionally independent. (1) *Proof for non-constant coordinates*: If $X _ {j}$ is continuous on an open interval slice at $x$, then $\frac{\partial}{\partial x _ {j}}(\sum _ {\ell=1}^{k} x _ {\ell}\beta _ {\ell}) = \beta _ {j}$; if $X _ {j} \in \lbrace0, 1\rbrace$ is binary with both $(x _ {-j}, 1)$ and $(x _ {-j}, 0)$ in $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$, then $m(x _ {-j}, 1) - m(x _ {-j}, 0) = (\sum _ {\ell \ne j} x _ {\ell}\beta _ {\ell} + \beta _ {j}) - (\sum _ {\ell \ne j} x _ {\ell}\beta _ {\ell}) = \beta _ {j}$. (2) *Two qualifications on* $\nabla m(x) = \beta$: First, when $X = (X _ {1}, \ldots, X _ {k-1}, 1)^{\prime}$ includes the constant $X _ {k} \equiv 1$ as in (2.12), $X _ {k}$ is neither continuous nor ${\lbrace0, 1\rbrace}$-binary (`Definition (2.14 regression derivative)`), so the regression derivative with respect to the $(k - 1) \times 1$ non-constant covariate vector $\tilde{X} = (X _ {1}, \ldots, X _ {k-1})^{\prime}$ is the $(k - 1) \times 1$ slope subvector $(\beta _ {1}, \ldots, \beta _ {k-1})^{\prime}$ (while $\nabla m(x) = \beta \in ℝ^{k}$ literally holds when $X$ consists of $k$ genuine continuous/binary regressors without a constant). Second, if components of $X$ include nonlinear functions or cross-products of underlying variables (such as $X _ {3} = X _ {1}^{2}$ or $X _ {5} = X _ {1}X _ {2}$ in Section 2.16), one cannot vary $X _ {1}$ holding $X _ {3}$ fixed, and the chain rule replaces individual $\beta _ {j}$ entries.

**Note.** Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 744-744; manuscript p. 30.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L612-L633)

---

### Definition (2.15 homoskedastic linear CEF model)

**Depends on:** Definition (2.15 linear CEF model), Definition 2.3

**Statement.**
**Homoskedastic Linear CEF Model**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$, with both $𝔼[e \mid X] = 0$ and $𝔼[e^{2} \mid X] = \sigma^{2} \in [0, \infty)$ holding $ℙ$-almost surely. Note that $𝔼[Y^{2}] \lt \infty$ follows if and only if $𝔼[(X^{\prime}\beta)^{2}] \lt \infty$ (in which case $𝔼[Y^{2}] = \beta^{\prime}𝔼[XX^{\prime}]\beta + \sigma^{2}$), and even joint conditional mean-and-variance constancy ($𝔼[e \mid X] = 0$, $𝔼[e^{2} \mid X] = \sigma^{2}$) is strictly weaker than $e {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$.

**Note.** Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 757-765; manuscript p. 30.

---

### Definition (2.16 interaction effect)

**Depends on:** Definition (2.14 regression derivative)

**Statement.**
We typically call $\beta _ {5}$ the **interaction effect**. Notice that it appears in both regression derivative equations and has a symmetric interpretation in each. If $\beta _ {5}\gt0$ then the regression derivative with respect to $x _ {1}$ is increasing in the level of $x _ {2}$ (and the regression derivative with respect to $x _ {2}$ is increasing in the level of $x _ {1}$ ), while if $\beta _ {5}\lt0$ the reverse is true.

**Referenced equations:**

$$
    m\left(x _ {1}, x _ {2}\right)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+x _ {1}^{2} \beta _ {3}+x _ {2}^{2} \beta _ {4}+x _ {1} x _ {2} \beta _ {5}+\beta _ {6} . \qquad (2.14)
$$

**Note (addendum).** Mathematical completion: For any $C^{2}$ conditional expectation function $m(x _ {1}, x _ {2})$ on an open subset of $ℝ^{2}$, the local interaction effect is the cross-partial derivative $\frac{\partial^{2} m}{\partial x _ {1}\partial x _ {2}}(x _ {1}, x _ {2}) = \frac{\partial^{2} m}{\partial x _ {2}\partial x _ {1}}(x _ {1}, x _ {2})$ (symmetric by Clairaut's theorem; Rudin (1976, Theorem 9.41)), which equals the constant $\beta _ {5}$ everywhere under (2.14) (whereas in nonlinear index models $m(x _ {1}, x _ {2}) = G(\gamma _ {0} + \gamma _ {1}x _ {1} + \gamma _ {2}x _ {2} + \gamma _ {3}x _ {1}x _ {2})$ with $G^{\prime\prime} \ne 0$, $\frac{\partial^{2} m}{\partial x _ {1}\partial x _ {2}} = \gamma _ {3}G^{\prime} + (\gamma _ {1} + \gamma _ {3}x _ {2})(\gamma _ {2} + \gamma _ {3}x _ {1})G^{\prime\prime}$ can be nonzero even when $\gamma _ {3} = 0$; Ai and Norton (2003)).

**Note.** The fifth coefficient multiplies the product of the two regressors in Eq. 2.14. Section 2.16 Linear CEF with Nonlinear Effects. Source passage: Ch_02/Ch_02.md, lines 793-793; manuscript p. 31.

**Note (references).** (1) Ai, Chunrong and Edward C. Norton (2003): “Interaction terms in logit and probit models,” *Economics Letters*, 80, 123-129. · [DOI 10.1016/s0165-1765(03)00032-6](https://doi.org/10.1016/s0165-1765%2803%2900032-6) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition (2.17 dummy variable)

**Depends on:** none

**Statement.**
This simplest example is a **binary** variable which takes only two distinct values. For example, in traditional data sets the variable *gender* takes only the values *man* and *woman* (or male and female). Binary variables are extremely common in econometric applications and are alternatively called **dummy variables** or **indicator variables**.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 799-799; manuscript p. 31.

---

### Definition (2.17 saturated dummy variable regression model)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
If there are three dummy variables $X _ {1}, X _ {2}, X _ {3}$, then $𝔼\left[Y \mid X _ {1}, X _ {2}, X _ {3}\right]$ takes at most $2^{3}=8$ distinct values and can be written as the linear function

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}, X _ {3}\right]=\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+\beta _ {3} X _ {3}+\beta _ {4} X _ {1} X _ {2}+\beta _ {5} X _ {1} X _ {3}+\beta _ {6} X _ {2} X _ {3}+\beta _ {7 X 1} X _ {2} X _ {3}+\beta _ {8}
$$

which has eight regressors including the intercept.

In general, if there are $p$ dummy variables $X _ {1}, \ldots, X _ {p}$ then the $\mathop{\mathrm{CEF}}\nolimits 𝔼\left[Y \mid X _ {1}, X _ {2}, \ldots, X _ {p}\right]$ takes at most $2^{p}$ distinct values and can be written as a linear function of the $2^{p}$ regressors including $X _ {1}, X _ {2}, \ldots, X _ {p}$ and all cross-products. A linear regression model which includes all $2^{p}$ binary interactions is called a **saturated dummy variable regression model**. It is a complete model of the conditional expectation. In contrast, a model with no interactions equals

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}, \ldots, X _ {p}\right]=\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+\cdots+\beta _ {p} X _ {p}+\beta _ {p} .
$$

This has $p+1$ coefficients instead of $2^{p}$.

**Note (printed slip).** The display for three dummy variables prints its seventh term as β with subscript “7X1” followed by X₂X₃. Read β₇X₁X₂X₃.

**Note (printed slip).** The display for the model with no interactions prints β₁X₁ + β₂X₂ + ⋯ + β_p X_p + β_p, using β_p both for the last slope and for the intercept. Read the intercept as a separate coefficient β\_{p+1}, consistent with the count of p + 1 coefficients in the next sentence.

**Note (addendum).** Mathematical completion: Complementing the two printed-slip notes, here is the general proof that *every* conditional expectation given $p$ binary variables $(X _ {1}, \ldots, X _ {p}) \in \lbrace0, 1\rbrace^{p}$ (with $𝔼\vert Y\vert \lt \infty$) has an exact $2^{p}$-term multilinear representation: let $Z := (\mathbb{1}\lbrace(X _ {1}, \ldots, X _ {p}) = s\rbrace) _ {s \in \lbrace0, 1\rbrace^{p}} \in ℝ^{2^{p}}$ collect the $2^{p}$ mutually exclusive cell indicators and let $W := (\prod _ {j \in A} X _ {j}) _ {A \subseteq \lbrace1, \ldots, p\rbrace} \in ℝ^{2^{p}}$ collect all $2^{p}$ cross-product monomials (with $\prod _ {j \in \emptyset} X _ {j} := 1$). Ordering subsets by cardinality, $\prod _ {j \in A} X _ {j} = \sum _ {s \in \lbrace0, 1\rbrace^{p} : s _ {j} = 1\mkern5mu \forall j \in A} \mathbb{1}\lbrace(X _ {1}, \ldots, X _ {p}) = s\rbrace$ expresses $W = 𝑻Z$ via a $2^{p} \times 2^{p}$ upper unitriangular matrix $𝑻$ ($\det 𝑻 = 1$), whose integer inverse (Möbius inversion on the Boolean lattice: $\mathbb{1}\lbrace X = s\rbrace = \prod _ {j=1}^{p} X _ {j}^{s _ {j}}(1 - X _ {j})^{1 - s _ {j}}$) expresses every function $m(X) = \sum _ {s \in \lbrace0, 1\rbrace^{p}} \mu _ {s}\mathbb{1}\lbrace X = s\rbrace = \boldsymbol{\mu}^{\prime}Z = (𝑻^{\prime-1}\boldsymbol{\mu})^{\prime}W$ uniquely in $W$. Furthermore, because $𝔼[ZZ^{\prime}] = \mathop{\mathrm{diag}}\nolimits(ℙ[X = s] : s \in \lbrace0, 1\rbrace^{p})$, congruence $𝔼[WW^{\prime}] = 𝑻𝔼[ZZ^{\prime}]𝑻^{\prime}$ proves that the saturated design matrix $𝔼[WW^{\prime}]$ is positive definite (`Assumption 2.1` part 3) if and only if *every* cell has positive mass, $ℙ[(X _ {1}, \ldots, X _ {p}) = s] \gt 0$ for all $s \in \lbrace0, 1\rbrace^{p}$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 866-880; manuscript p. 32-33.

---

### Assumption 2.1

**Depends on:** none

**Regime.** Population linear projection with finite second moments and a positive definite regressor second-moment matrix.

**Statement.**
**Assumption 2.1**

1. $𝔼\left[Y^{2}\right]\lt\infty$.
2. $𝔼\Vert X\Vert^{2}\lt\infty$.
3. $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, require $Y : \Omega \to ℝ$ and $X : \Omega \to ℝ^{k}$ ($k \ge 1$) to be Borel-measurable with $Y \in L^{2}(ℙ)$ ($𝔼[Y^{2}] \lt \infty$), $X \in L^{2}(\Omega; ℝ^{k})$ ($𝔼\Vert X\Vert^{2} = \sum _ {j=1}^{k} 𝔼[X _ {j}^{2}] \lt \infty$ by linearity of expectation, since $\Vert X\Vert^{2} = \sum _ {j=1}^{k} X _ {j}^{2}$; `hansen_2022_probabilitystatistics :: Theorem 4.23` is the first-moment analogue), and symmetric matrix $𝑸 _ {XX} = 𝔼[XX^{\prime}] \in ℝ^{k \times k}$ positive definite (`Matrix.PosDef` in `Mathlib`). Note the imprecise sentence after the box saying part 3 is equivalent to "the columns of the matrix $𝑸 _ {X X}$ are linearly independent and that the matrix is invertible": for a general square matrix, invertibility is strictly weaker than positive definiteness, *but* because $𝑸 _ {X X}$ is already symmetric positive semidefinite ($c^{\prime}𝑸 _ {XX}c = 𝔼[(c^{\prime}X)^{2}] \ge 0$), all five conditions are equivalent (Horn and Johnson (2012, Corollary 7.1.7 and Observation 7.1.6)): (i) $𝑸 _ {XX} \gt 0$; (ii) $\lambda _ {\min}(𝑸 _ {XX}) \gt 0$; (iii) $\det(𝑸 _ {XX}) \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {XX}) = k$, i.e. columns of $𝑸 _ {X X}$ are linearly independent); (iv) $c^{\prime}X = 0$ $ℙ$-almost surely implies $c = 0$ (linear independence of $X _ {1}, \ldots, X _ {k}$ in $L^{2}(ℙ){}$); and (v) $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ is not contained in any proper linear hyperplane of $ℝ^{k}$.

**Note.** Section 2.18 uses the Euclidean norm for X. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 947-951; manuscript p. 34.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L81-L89)

---

### Definition (2.18 linear predictor and prediction error)

**Depends on:** Definition (2.11 mean squared prediction error)

**Statement.**
A linear predictor for $Y$ is a function $X^{\prime} \beta$ for some $\beta \in ℝ^{k}$. The mean squared prediction error is

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] . \qquad (2.17)
$$

The **best linear predictor** of $Y$ given $X$, written $𝒫[Y \mid X]$, is found by selecting the $\beta$ which minimizes $S(\beta)$.

**Note.** Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 957-963; manuscript p. 34.

---

### Definition 2.5

**Depends on:** Definition (2.18 linear predictor and prediction error)

**Statement.**
**Definition 2.5** The **Best Linear Predictor** of $Y$ given $X$ is

$$
    𝒫[Y \mid X]=X^{\prime} \beta
$$

where $\beta$ minimizes the mean squared prediction error

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] .
$$

The minimizer

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b) \qquad (2.18)
$$

is called the **Linear Projection Coefficient**.

**Note (addendum).** Mathematical completion: Under `Assumption 2.1` parts 1–2 ($𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$), the linear span $ℳ _ {X} := \lbrace X^{\prime}b : b \in ℝ^{k}\rbrace$ is a finite-dimensional—hence closed—linear subspace of the Hilbert space $L^{2}(\Omega, ℱ, ℙ)$, so by the Hilbert-space projection theorem (Bass (2024, Proposition 19.9 and Remark 19.11)) the best linear predictor $𝒫[Y \mid X] = \mathop{\mathrm{argmin}}\nolimits _ {Z \in ℳ _ {X}} 𝔼[(Y - Z)^{2}]$ *always* exists and is unique up to $ℙ$-null sets even when $𝑸 _ {X X}$ is singular; adding `Assumption 2.1` part 3 ($𝑸 _ {XX} \gt 0$) makes the coordinate map $b \mapsto X^{\prime}b$ injective from $ℝ^{k}$ into $L^{2}(ℙ)$ so that the linear projection coefficient $\beta \in ℝ^{k}$ in (2.18) is also unique.

**Note.** Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 965-983; manuscript p. 34.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Result (2.18 explicit linear projection)

**Depends on:** Assumption 2.1, Definition 2.5

**Regime.** Population linear projection, inherited: Assumption 2.1.

**Delivers.** Normal equations and the unique population best linear predictor.

**Statement.**
We now have an explicit expression for the best linear predictor:

$$
    𝒫[Y \mid X]=X^{\prime}\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

This expression is also referred to as the **linear projection** of $Y$ on $X$.

**Referenced equations:**

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] . \qquad (2.17)
$$

**Proof.**
We now calculate an explicit expression for its value. The mean squared prediction error (2.17) can be written out as a quadratic function of $\beta$ :

$$
    S(\beta)=𝔼\left[Y^{2}\right]-2 \beta^{\prime} 𝔼[X Y]+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta . \qquad (2.19)
$$

The quadratic structure of $S(\beta)$ means that we can solve explicitly for the minimizer. The first-order condition for minimization (from Appendix A.20) is

$$
    0=\frac{\partial}{\partial \beta} S(\beta)=-2 𝔼[X Y]+2 𝔼\left[X X^{\prime}\right] \beta . \qquad (2.20)
$$

Rewriting (2.20) as

$$
    2 𝔼[X Y]=2 𝔼\left[X X^{\prime}\right] \beta
$$

and dividing by 2, this equation takes the form

$$
    𝑸 _ {X Y}=𝑸 _ {X X} \beta \qquad (2.21)
$$

where $𝑸 _ {X Y}=𝔼[X Y]$ is $k \times 1$ and $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is $k \times k$. The solution is found by inverting the matrix $𝑸 _ {X X}$, and is written

$$
    \beta=𝑸 _ {X X}^{-1} 𝑸 _ {X Y}
$$

or

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (2.22)
$$

It is worth taking the time to understand the notation involved in the expression (2.22). $𝑸 _ {X X}$ is a $k \times k$ matrix and $𝑸 _ {X Y}$ is a $k \times 1$ column vector. Therefore, alternative expressions such as $\frac{𝔼[X Y]}{𝔼\left[X X^{\prime}\right]}$ or $𝔼[X Y]\left(𝔼\left[X X^{\prime}\right]\right)^{-1}$ are incoherent and incorrect. We also can now see the role of Assumption 2.1.3. It is equivalent to assuming that $𝑸 _ {X X}$ has an inverse $𝑸 _ {X X}^{-1}$ which is necessary for the solution to the normal equations (2.21) to be unique, and equivalently for (2.22) to be uniquely defined. In the absence of Assumption 2.1.3 there could be multiple solutions to the equation (2.21).

**Note (addendum).** Mathematical completion (global optimality without calculus and exact characterization when $𝑸 _ {X X}$ is singular): Under `Assumption 2.1`, $𝑸 _ {XX} \in ℝ^{k \times k}$ is finite, symmetric, and positive definite and $𝑸 _ {XY} \in ℝ^{k}$ is finite (`Theorem 2.9` part 1); setting $\beta := 𝑸 _ {XX}^{-1}𝑸 _ {XY}$, every $b \in ℝ^{k}$ satisfies $Y - X^{\prime}b = (Y - X^{\prime}\beta) + X^{\prime}(\beta - b)$ with cross-term $𝔼[(Y - X^{\prime}\beta)X^{\prime}(\beta - b)] = (𝑸 _ {XY} - 𝑸 _ {XX}\beta)^{\prime}(\beta - b) = 0$, giving the global Pythagorean identity $S(b) = S(\beta) + (\beta - b)^{\prime}𝑸 _ {XX}(\beta - b) \ge S(\beta)$, where strict positive definiteness $𝑸 _ {XX} \gt 0$ implies $S(b) \gt S(\beta)$ for all $b \ne \beta$ (confirming $\beta$ is the unique global minimizer on $ℝ^{k}$, not merely a stationary point). *Singular case* (when `Assumption 2.1` part 3 fails so $𝑸 _ {XX} \ge 0$ has $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {XX}) \lt k$, retaining $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$): For every $v \in \ker(𝑸 _ {XX})$, $𝔼[(v^{\prime}X)^{2}] = v^{\prime}𝑸 _ {XX}v = 0$ forces $v^{\prime}X = 0$ $ℙ$-a.s. and hence $v^{\prime}𝑸 _ {XY} = 𝔼[(v^{\prime}X)Y] = 0$, proving $𝑸 _ {XY} \in (\ker 𝑸 _ {XX})^{\perp} = \mathop{\mathrm{col}}\nolimits(𝑸 _ {XX})$. Consequently, the normal equations $𝑸 _ {X X}b = 𝑸 _ {X Y}$ are *always* consistent, the set of global minimizers of $S(b)$ is the affine subspace $𝑸 _ {XX}^{-}𝑸 _ {XY} + \ker(𝑸 _ {XX})$ where $𝑸 _ {X X}^{-}$ is the Moore–Penrose generalized inverse (`Definition (A.6 Moore-Penrose generalized inverse)`; Penrose (1955, Theorem 2), Magnus and Neudecker (2019, Theorem 2.12)), $\beta^{\ast} := 𝑸 _ {XX}^{-}𝑸 _ {XY}$ is the unique minimum-Euclidean-norm solution, and all solutions yield the *same* $ℙ$-a.s. unique predictor $𝒫[Y \mid X] = X^{\prime}𝑸 _ {XX}^{-}𝑸 _ {XY}$ since $X^{\prime}v = 0$ $ℙ$-a.s. for all $v \in \ker(𝑸 _ {XX})$.

**Note.** Section 2.18 differentiates the quadratic expected loss and solves the resulting normal equations before displaying the predictor. Section 2.18 cites the matrix derivatives in Appendix A.20 for its first-order condition. The printed reference “Assumption 2.1.3” denotes part 3 of Assumption 2.1. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1023-1029; proof lines 985-1021; manuscript p. 35.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Penrose, Roger (1955): “A generalized inverse for matrices,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 51, 406-413. · [DOI 10.1017/s0305004100030401](https://doi.org/10.1017/s0305004100030401)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L225-L247)

---

### Definition (2.18 projection error)

**Depends on:** Definition 2.5, Definition (2.8 CEF error)

**Statement.**
The **projection error** is

$$
    e=Y-X^{\prime} \beta . \qquad (2.23)
$$

This equals the error (2.9) from the regression equation when (and only when) the conditional expectation is linear in $X$, otherwise they are distinct.

Rewriting, we obtain a decomposition of $Y$ into linear predictor and error

$$
    Y=X^{\prime} \beta+e . \qquad (2.24)
$$

In general, we call equation (2.24) or $X^{\prime} \beta$ the best linear predictor of $Y$ given $X$, or the linear projection of $Y$ on $X$. Equation (2.24) is also often called the **regression** of $Y$ on $X$ but this can sometimes be confusing as economists use the term "regression" in many contexts. (Recall that we said in Section 2.15 that the linear CEF model is also called the linear regression model.)

**Referenced equations:**

$$
    Y=m(X)+e . \qquad (2.9)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 2.1`, the equivalence asserted in the text holds up to $ℙ$-null sets: $e _ {\mathrm{proj}} := Y - X^{\prime}\beta$ equals the CEF error $e _ {\mathrm{CEF}} := Y - m(X)$ $ℙ$-almost surely if and only if $m(X) = X^{\prime}b _ {0}$ $ℙ$-almost surely for some $b _ {0} \in ℝ^{k}$ (indeed, if $e _ {\mathrm{proj}} = e _ {\mathrm{CEF}}$ $ℙ$-a.s. then $m(X) = X^{\prime}\beta$ $ℙ$-a.s.; conversely, if $m(X) = X^{\prime}b _ {0}$ $ℙ$-a.s. then `Result (2.25 equivalence of linear approximation and prediction)` gives $0 \le 𝔼[(m(X) - X^{\prime}\beta)^{2}] \le 𝔼[(m(X) - X^{\prime}b _ {0})^{2}] = 0$, forcing $X^{\prime}\beta = m(X)$ and $e _ {\mathrm{proj}} = e _ {\mathrm{CEF}}$ $ℙ$-a.s.).

**Note.** Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1031-1045; manuscript p. 35.

---

### Result (2.18 projection error orthogonality)

**Depends on:** Definition (2.18 projection error), Result (2.18 explicit linear projection)

**Regime.** Population linear projection, inherited: Assumption 2.1.

**Delivers.** Zero population cross moment of the regressor vector and projection error.

**Statement.**
An important property of the projection error $e$ is

$$
    𝔼[X e]=0 . \qquad (2.25)
$$

**Referenced equations:**

$$
    e=Y-X^{\prime} \beta . \qquad (2.23)
$$

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (2.22)
$$

**Proof.**
To see this, using the definitions (2.23) and (2.22) and the matrix properties $𝑨 𝑨^{-1}=𝑰$ and $𝑰 𝒂=𝒂$,

$$
    \begin{aligned}
    𝔼[X e] & =𝔼\left[X\left(Y-X^{\prime} \beta\right)\right] \cr
    & =𝔼[X Y]-𝔼\left[X X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & =0 \qquad (2.26)
    \end{aligned}
$$

as claimed.

**Note (addendum).** Mathematical completion: Under `Assumption 2.1`, `Theorem 2.9` parts 1 and 4 establish $XY \in L^{1}(\Omega; ℝ^{k})$ and $XX^{\prime}\beta \in L^{1}(\Omega; ℝ^{k})$, legitimizing finite-dimensional Bochner-integral linearity $𝔼[X(Y - X^{\prime}\beta)] = 𝔼[XY] - 𝔼[XX^{\prime}]\beta = 0$. Moreover, $𝔼[X e] = 0$ is both necessary and sufficient for $\beta \in ℝ^{k}$ to minimize $S(b)$ (since $S(b) - S(\beta) = 2(\beta - b)^{\prime}𝔼[Xe] + (\beta - b)^{\prime}𝑸 _ {XX}(\beta - b){}$). Highlight the fundamental Lean-4 distinction between CEF error (`Theorem 2.4`) and linear projection error: $𝔼[X e] = 0$ enforces orthogonality *only* against linear functions $X^{\prime}c$ ($c \in ℝ^{k}$) and does *not* imply $𝔼[e \mid X] = 0$ or $𝔼[h(X)e] = 0$ for nonlinear $h$—for example, if $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$ with regressor vector $\tilde{X} = (X, 1)^{\prime}$, then $𝒫[Y \mid \tilde{X}] = 1$ and $e = X^{2} - 1$ satisfies $𝔼[\tilde{X}e] = (0, 0)^{\prime}$, yet $𝔼[e \mid X] = X^{2} - 1 \ne 0$ and $𝔼[X^{2}e] = 𝔼[X^{4} - X^{2}] = 2 \ne 0$.

**Note.** Section 2.18 substitutes the explicit projection coefficient into the regressor-error moment. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1047-1051; proof lines 1053-1063; manuscript p. 35.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L249-L279)

---

### Result (2.18 mean-zero projection error with a constant)

**Depends on:** Result (2.18 projection error orthogonality), Definition (2.18 projection error)

**Regime.** Population linear projection with a constant among the regressors, inherited: Assumption 2.1.

**Delivers.** Zero mean for the projection error and zero covariance with each regressor.

**Statement.**
Thus the projection error has a mean of zero when the regressor vector contains a constant. (When $X$ does not have a constant (2.28) is not guaranteed. As it is desirable for $e$ to have a zero mean this is a good reason to always include a constant in any regression model.)

It is also useful to observe that because $\mathop{\mathrm{cov}}\nolimits\left(X _ {j}, e\right)=𝔼\left[X _ {j} e\right]-𝔼\left[X _ {j}\right] 𝔼[e]$, then (2.27)-(2.28) together imply that the variables $X _ {j}$ and $e$ are uncorrelated.

**Referenced equations:**

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k-1} \cr
    1
    \end{array}\right) . \qquad (2.12)
$$

$$
    𝔼[X e]=0 . \qquad (2.25)
$$

**Proof.**
Equation (2.25) is a set of $k$ equations, one for each regressor. In other words, (2.25) is equivalent to

$$
    𝔼\left[X _ {j} e\right]=0 \qquad (2.27)
$$

for $j=1, \ldots, k$. As in (2.12), the regressor vector $X$ typically contains a constant, e.g. $X _ {k}=1$. In this case (2.27) for $j=k$ is the same as

$$
    𝔼[e]=0 . \qquad (2.28)
$$

**Note (addendum).** Mathematical completion: More generally than literally listing $X _ {k} = 1$, under `Assumption 2.1` the projection error satisfies $𝔼[e] = 0$ (and hence $\mathop{\mathrm{cov}}\nolimits(X _ {j}, e) = 𝔼[X _ {j}e] - 𝔼[X _ {j}]𝔼[e] = 0$ for all $j = 1, \ldots, k$) whenever the constant ${1}$ lies in the linear span of the regressors, i.e., there exists $c \in ℝ^{k}$ with $c^{\prime}X = 1$ $ℙ$-almost surely (covering both an explicit intercept $c = 𝒆 _ {k}$ and exhaustive dummy sets such as $(D, 1 - D)^{\prime}$ with $c = (1, 1)^{\prime}$), since $𝔼[e] = 𝔼[(c^{\prime}X)e] = c^{\prime}𝔼[Xe] = 0$. When $1 \notin \mathop{\mathrm{span}}\nolimits(X _ {1}, \ldots, X _ {k})$, both $𝔼[e] = 0$ and $\mathop{\mathrm{cov}}\nolimits(X _ {j}, e) = 0$ can fail: for $X \sim \mathrm{Uniform}(0, 1)$ ($k = 1$, no intercept) and $Y \equiv 1$, $𝔼[X^{2}] = 1/3$ and $𝔼[X Y] = 1/2$ give $\beta = 3/2$ and $e = 1 - \frac{3}{2}X$, which satisfies $𝔼[X e] = 0$ yet has $𝔼[e] = \frac{1}{4} \ne 0$ and $\mathop{\mathrm{cov}}\nolimits(X, e) = -\frac{1}{8} \ne 0$.

**Note.** The preceding displays take the component of the orthogonality restriction corresponding to the constant. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1077-1079; proof lines 1065-1075; manuscript p. 36.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L281-L305). Also: [`result_2_18_mean_zero_projection_error_span`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L994-L1031)

---

### Theorem 2.9

**Depends on:** Assumption 2.1, Definition 2.5, Result (2.18 projection error orthogonality), Result (2.18 mean-zero projection error with a constant), Result (2.18 explicit linear projection), Result (Expectation Inequality B.30), Result (Cauchy-Schwarz Inequality B.32), Result (Minkowski's Inequality B.34)

**Regime.** Population linear projection, inherited: Assumption 2.1. Part 5 includes a constant. Part 6 assumes finite rth absolute moments of Y and the regressor norm for r at least two.

**Delivers.** Existence and uniqueness, the explicit projection, error orthogonality and moment bounds.

**Statement.**
**Theorem 2.9 Properties of Linear Projection Model**
Under Assumption 2.1,

1. The moments $𝔼\left[X X^{\prime}\right]$ and $𝔼[X Y]$ exist with finite elements.
2. The linear projection coefficient (2.18) exists, is unique, and equals

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

3. The best linear predictor of $Y$ given $X$ is

$$
    𝒫(Y \mid X)=X^{\prime}\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

4. The projection error $e=Y-X^{\prime} \beta$ exists. It satisfies $𝔼\left[e^{2}\right]\lt\infty$ and $𝔼[X e]=0$.
5. If $X$ contains an constant, then $𝔼[e]=0$.
6. If $𝔼\vert Y\vert^{r}\lt\infty$ and $𝔼\Vert X\Vert^{r}\lt\infty$ for $r \geq 2$ then $𝔼\vert e\vert^{r}\lt\infty$.

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b) \qquad (2.18)
$$

$$
    \Vert 𝔼[Y]\Vert \leq 𝔼\Vert Y\Vert . \qquad (\text{B.30})
$$

$$
    \left\Vert 𝒂 𝒂^{\prime}\right\Vert _ {F}=\Vert 𝒂\Vert^{2} . \qquad (\text{A.17})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

$$
    \begin{aligned}
    𝔼[X e] & =𝔼\left[X\left(Y-X^{\prime} \beta\right)\right] \cr
    & =𝔼[X Y]-𝔼\left[X X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & =0 \qquad (2.26)
    \end{aligned}
$$

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    𝔼\left[X _ {j} e\right]=0 \qquad (2.27)
$$

$$
    𝔼[e]=0 . \qquad (2.28)
$$

**Proof.**
For part 1, by the expectation inequality (B.30), (A.17) and Assumption 2.1,

$$
    \left\Vert 𝔼\left[X X^{\prime}\right]\right\Vert \leq 𝔼\left\Vert X X^{\prime}\right\Vert=𝔼\Vert X\Vert^{2}\lt\infty .
$$

Similarly, using the expectation inequality (B.30), the Cauchy-Schwarz inequality (B.32), and Assumption 2.1,

$$
    \Vert 𝔼[X Y]\Vert \leq 𝔼\Vert X Y\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\left[Y^{2}\right]\right)^{1 / 2}\lt\infty .
$$

Thus the moments $𝔼[X Y]$ and $𝔼\left[X X^{\prime}\right]$ are finite and well defined.

For part 2, the coefficient $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ is well defined because $\left(𝔼\left[X X^{\prime}\right]\right)^{-1}$ exists under Assumption 2.1.

Part 3 follows from Definition 2.5 and part 2.

For part 4, first note that

$$
    \begin{aligned}
    𝔼\left[e^{2}\right] & =𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] \cr
    & =𝔼\left[Y^{2}\right]-2 𝔼\left[Y X^{\prime}\right] \beta+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta \cr
    & =𝔼\left[Y^{2}\right]-𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & \leq 𝔼\left[Y^{2}\right]\lt\infty .
    \end{aligned}
$$

The first inequality holds because $𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ is a quadratic form and therefore necessarily non-negative. Second, by the expectation inequality (B.30), the Cauchy-Schwarz inequality (B.32), and Assumption 2.1,

$$
    \Vert 𝔼[X e]\Vert \leq 𝔼\Vert X e\Vert=\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\left[e^{2}\right]\right)^{1 / 2}\lt\infty .
$$

It follows that the expectation $𝔼[X e]$ is finite, and is zero by the calculation (2.26).

For part 6, applying Minkowski's inequality (B.34) to $e=Y-X^{\prime} \beta$,

$$
    \begin{aligned}
    \left(𝔼\vert e\vert^{r}\right)^{1 / r} & =\left(𝔼\left\vert Y-X^{\prime} \beta\right\vert^{r}\right)^{1 / r} \cr
    & \leq\left(𝔼\vert Y\vert^{r}\right)^{1 / r}+\left(𝔼\left\vert X^{\prime} \beta\right\vert^{r}\right)^{1 / r} \cr
    & \leq\left(𝔼\vert Y\vert^{r}\right)^{1 / r}+\left(𝔼\Vert X\Vert^{r}\right)^{1 / r}\Vert\beta\Vert\lt\infty,
    \end{aligned}
$$

the final inequality by assumption.

**Note (printed slip).** In the proof of part 4 the display prints E‖Xe‖ = (E‖X‖²)^{1/2}(E[e²])^{1/2}. The Cauchy-Schwarz inequality gives ≤ at that step, as in the parallel display for E‖XY‖ in the proof of part 1. The conclusion that E[Xe] is finite is unaffected.

**Note (addendum).** Mathematical completion (completing all six proof steps in Section 2.33): Complementing the printed-slip note in part 4, four refinements make the Section 2.33 proof completely self-contained in `Mathlib`: (1) In part 1, the matrix norm in $\Vert 𝔼[XX^{\prime}]\Vert \le 𝔼\Vert XX^{\prime}\Vert = 𝔼\Vert X\Vert^{2} \lt \infty$ is the Frobenius norm $\Vert\cdot\Vert _ {F}$ matching (A.17) (though for rank-one $XX^{\prime}$, $\Vert XX^{\prime}\Vert _ {2} = \Vert XX^{\prime}\Vert _ {F} = \Vert X\Vert^{2}$ as well), bounding each $(i, j)$ entry via $\vert 𝔼[X _ {i}X _ {j}]\vert \le \Vert 𝔼[XX^{\prime}]\Vert _ {F} \lt \infty$. (2) In part 2, Section 2.33 checks only that $\beta := 𝑸 _ {XX}^{-1}𝑸 _ {XY}$ is well-defined because $𝑸 _ {X X}^{-1}$ exists, omitting the verification inside the proof block that $\beta$ uniquely solves $\mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} S(b)$ in (2.18): by `Result (2.18 minimization of a quadratic function)`, $S(b) = (𝔼[Y^{2}] - 𝑸 _ {XY}^{\prime}𝑸 _ {XX}^{-1}𝑸 _ {XY}) + (b - \beta)^{\prime}𝑸 _ {XX}(b - \beta)$ for all $b \in ℝ^{k}$, and $𝑸 _ {XX} \gt 0$ implies $(b - \beta)^{\prime}𝑸 _ {XX}(b - \beta) \gt 0$ for every $b \ne \beta$, proving unique global optimality. (3) In part 4, $𝑸 _ {XX} \gt 0$ implies $𝑸 _ {XX}^{-1} \gt 0$ (`Theorem A.4` or $v^{\prime}𝑸 _ {XX}^{-1}v = (𝑸 _ {XX}^{-1}v)^{\prime}𝑸 _ {XX}(𝑸 _ {XX}^{-1}v) \ge 0$), justifying $𝑸 _ {YX}𝑸 _ {XX}^{-1}𝑸 _ {XY} \ge 0$, and in part 5 (proved in (2.27)–(2.28) and omitted from Section 2.33), if $X _ {j _ {0}} = 1$ $ℙ$-a.s., row $j _ {0}$ of $𝔼[X e] = 0$ gives $𝔼[e] = 0$. (4) In part 6, the second inequality uses $\vert X^{\prime}\beta\vert \le \Vert X\Vert\thinspace\Vert\beta\Vert$ pointwise (`Result (Schwarz Inequality B.12)`) so $(𝔼\vert X^{\prime}\beta\vert^{r})^{1/r} \le \Vert\beta\Vert(𝔼\Vert X\Vert^{r})^{1/r}$ (note that under `Assumption 2.1`, $𝔼\vert e\vert^{r} \lt \infty$ actually holds for all $r \in [1, 2)$ automatically via `Result (Lyapunov's Inequality B.35)`).

**Note.** Section 2.33 gives the technical proof. Section 2.18 derives the constant-regressor implication in part 5. The separate result on the mean-zero projection error contains that argument. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1083-1097; proof lines 1993-2040; manuscript p. 36.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L307-L334). Also: [`theorem_2_9_memLp_error`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1058-L1068), [`theorem_2_9_memLp_error_le_two`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1070-L1077)

---

[Previous part](part_01.md) · [Next part](part_03.md)
