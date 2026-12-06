[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.6

**Depends on:** Definition 10.2, Definition 10.6, Definition (10.7 likelihood score), Theorem 10.4

**Regime.** i.i.d. correctly specified model, fixed support, interior true parameter and unbiased estimator.

**Delivers.** The inverse sample information bounds the covariance of every unbiased estimator from below.

**Statement.**
**Theorem 10.6** **Cramér-Rao Lower Bound**. Assume that the model is correctly specified, the support of $X$ does not depend on $\theta$, and $\theta _ {0}$ lies in the interior of $\Theta$. If $\widetilde{\theta}$ is an unbiased estimator of $\theta$ then $\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] \geq\left(n ℐ _ {\theta}\right)^{-1}$.

**Proof.**
Write $x=\left(x _ {1}, \ldots, x _ {n}\right)^{\prime}$ and $X=\left(X _ {1}, \ldots, X _ {n}\right)^{\prime}$. The joint density of $X$ is

$$
    f(x \mid \theta)=f\left(x _ {1} \mid \theta\right) \times \cdots \times f\left(x _ {n} \mid \theta\right) .
$$

The likelihood score is

$$
    S _ {n}(\theta)=\frac{\partial}{\partial \theta} \log f(X \mid \theta) .
$$

Let $\widetilde{\theta}$ be an unbiased estimator of $\theta$. Write it as $\widetilde{\theta}(X)$ to indicate that it is a function of $X$. Let $𝔼 _ {\theta}$ denote expectation with respect to the density $f(x \mid \theta)$, meaning $𝔼 _ {\theta}[g(X)]=\int g(x) f(x \mid \theta) d x$. Unbiasedness of $\widetilde{\theta}$ means that its expectation is $\theta$ for any value. Thus for all $\theta$

$$
    \theta=𝔼 _ {\theta}[\tilde{\theta}(X)]=\int \tilde{\theta}(x) f(x \mid \theta) d x .
$$

The vector derivative of the left side is

$$
    \frac{\partial}{\partial \theta^{\prime}} \theta=𝑰 _ {m}
$$

and the vector derivative of the right side is

$$
    \begin{aligned}
    \frac{\partial}{\partial \theta^{\prime}} \int \widetilde{\theta}(x) f(x \mid \theta) d x & =\int \widetilde{\theta}(x) \frac{\partial}{\partial \theta^{\prime}} f(x \mid \theta) d x \cr
    & =\int \widetilde{\theta}(x) \frac{\partial}{\partial \theta^{\prime}} \log f(x \mid \theta) f(x \mid \theta) d x .
    \end{aligned}
$$

Evaluated at the true value this is

$$
    𝔼\left[\tilde{\theta}(X) S _ {n}\left(\theta _ {0}\right)^{\prime}\right]=𝔼\left[\left(\tilde{\theta}-\theta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right]
$$

where the equality holds since $𝔼\left[S _ {n}\left(\theta _ {0}\right)\right]=0$ by Theorem 10.4. Setting the two derivatives equal we obtain

$$
    𝑰 _ {m}=𝔼\left[\left(\tilde{\theta}-\theta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right] .
$$

Let $𝑽=\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}]$. We have shown that the covariance matrix of stacked $\widetilde{\theta}-\theta _ {0}$ and $S _ {n}\left(\theta _ {0}\right)$ is

$$
    \left[\begin{array}{cc}
    𝑽 & 𝑰 _ {m} \cr
    𝑰 _ {m} & n ℐ _ {\theta}
    \end{array}\right] .
$$

Since it is a covariance matrix it is positive semi-definite and thus remains so if we pre- and post-multiply by the same matrix, e.g.

$$
    \left[\begin{array}{ll}
    𝑰 _ {m} & -\left(n ℐ _ {\theta}\right)^{-1}
    \end{array}\right]\left[\begin{array}{cc}
    𝑽 & 𝑰 _ {m} \cr
    𝑰 _ {m} & n ℐ _ {\theta}
    \end{array}\right]\left[\begin{array}{c}
    𝑰 _ {m} \cr
    -\left(n ℐ _ {\theta}\right)^{-1}
    \end{array}\right]=𝑽-\left(n ℐ _ {\theta}\right)^{-1} \geq 0 .
$$

This implies $𝑽 \geq\left(n ℐ _ {\theta}\right)^{-1}$, as claimed.

**Note (addendum).** Mathematical completion: Complete regularity hypotheses on $(𝒳^{n}, ℬ^{\otimes n}, \mu^{\otimes n})$ ($n \ge 1$) require: (i) positive definiteness $ℐ _ {\theta} \gt 0$ with $𝔼 _ {\theta _ {0}}\Vert S\Vert^{2} \lt \infty$ so $(nℐ _ {\theta})^{-1}$ exists (for $X \sim \mathrm{N}(\theta^{3}, 1)$ at $\theta _ {0} = 0$, $S = 0$ gives singular $ℐ _ {\theta} = 0$ and no finite-variance unbiased estimator exists); (ii) $𝔼 _ {\theta _ {0}}\Vert\widetilde{\theta}(X)\Vert^{2} \lt \infty$ so $𝑽 = \mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta}]$ is finite; (iii) *local* unbiasedness $𝔼 _ {\theta}[\widetilde{\theta}(X)] = \theta$ for all $\theta$ in an open ball $U \subseteq \mathop{\mathrm{int}}\nolimits(\Theta)$ around $\theta _ {0}$ (the constant estimator $\widetilde{\theta}(X) \equiv \theta _ {0}$ satisfies $𝔼 _ {\theta _ {0}}[\widetilde{\theta}] = \theta _ {0}$ at $\theta _ {0}$ alone with $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta}] = 0 \lt (nℐ _ {\theta})^{-1}$); and (iv) either dominated differentiation on $U$—parameter-independent support $𝒮 = \lbrace x \in 𝒳 : f(x \mid \theta) \gt 0\rbrace$, $\mu$-a.e. differentiability of $\theta \mapsto f(x \mid \theta)$ with $\sup _ {\theta \in U}\Vert\nabla _ {\theta} f(x \mid \theta)\Vert \le g _ {1}(x) \in L^{1}(\mu)$, and a joint envelope $\sup _ {\theta \in U}\Vert\widetilde{\theta}(x)\Vert\thinspace\Vert\nabla _ {\theta} f _ {n}(x \mid \theta)\Vert \le H(x) \in L^{1}(\mu^{\otimes n})$ for $f _ {n}(x \mid \theta) = \prod _ {i=1}^{n} f(x _ {i} \mid \theta)$ justifying `Theorem A.14` and `Theorem A.26` (Bass (2024, Theorem 7.9))—or, without dominating envelopes, DQM of $\theta \mapsto \sqrt{f(\cdot \mid \theta)}$ at $\theta _ {0}$ (van der Vaart (1998, Theorem 7.2)) plus continuity of $\theta \mapsto \mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta}]$ at $\theta _ {0}$, both yielding $\mathop{\mathrm{cov}}\nolimits _ {\theta _ {0}}(\widetilde{\theta}, S _ {n}(\theta _ {0})) = 𝑰 _ {m}$. For the skipped score-variance step, $S _ {n}(\theta _ {0}) = \sum _ {i=1}^{n} S _ {i}$ is a sum of i.i.d. single-observation scores with $𝔼 _ {\theta _ {0}}[S _ {i}] = 0$ (`Theorem 10.4`) and $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[S _ {i}] = ℐ _ {\theta}$, so independence gives $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[S _ {n}(\theta _ {0})] = nℐ _ {\theta}$; expanding the $L^{2}(P _ {\theta _ {0}})$-projection residual (Tsiatis (2006, Theorem 2.1)) gives $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta} - \theta _ {0} - (nℐ _ {\theta})^{-1}S _ {n}(\theta _ {0})] = 𝑽 - (nℐ _ {\theta})^{-1} - (nℐ _ {\theta})^{-1} + (nℐ _ {\theta})^{-1}(nℐ _ {\theta})(nℐ _ {\theta})^{-1} = 𝑽 - (nℐ _ {\theta})^{-1} \ge 0$ (with equality iff $\widetilde{\theta} - \theta _ {0} = (nℐ _ {\theta})^{-1}S _ {n}(\theta _ {0})$ $P _ {\theta _ {0}}$-a.s.); compare `hansen_2022_econometrics :: Result (5.14 Cramér-Rao lower bound)`. When parameter-independent support fails, the bound is false: for $X _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Uniform}(0, \theta)$ (${\theta \gt 0}$), $ℐ _ {\theta} = \theta^{-2}$ gives $(nℐ _ {\theta})^{-1} = \theta^{2}/n$, yet the unbiased estimator $\widetilde{\theta} = \frac{n+1}{n}\max _ {i \le n} X _ {i}$ has $\mathop{\mathrm{var}}\nolimits _ {\theta}[\widetilde{\theta}] = \frac{\theta^{2}}{n(n+2)} \lt \frac{\theta^{2}}{n}$.

**Note.** Section 10.9 Cramér-Rao Lower Bound. Source passage: Ch_10/Ch_10.md, lines 662-662; proof lines 1188-1256; manuscript p. 207.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7 (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L1196-L1242). Also: [`theorem_10_6`](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L710-L742)
