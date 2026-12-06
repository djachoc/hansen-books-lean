[Probability and Statistics: records](../README.md) / [`ch10`](../ch10.md) / part 2 of 3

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

---

### Definition 10.8

**Depends on:** Definition 10.6

**Statement.**
**Definition 10.8** The **Cramér-Rao Lower Bound (CRLB)** is $\left(n ℐ _ {\theta}\right)^{-1}$.

**Note (addendum).** Mathematical completion: Well-definedness of $(nℐ _ {\theta})^{-1} = n^{-1}ℐ _ {\theta}^{-1}$ requires $n \ge 1$, $𝔼\Vert S\Vert^{2} \lt \infty$, and strict positive definiteness (nonsingularity) $ℐ _ {\theta} \gt 0$.

**Note.** Section 10.9 Cramér-Rao Lower Bound. Source passage: Ch_10/Ch_10.md, lines 666-666; manuscript p. 207.

---

### Definition 10.9

**Depends on:** Definition 10.8

**Statement.**
**Definition 10.9** An estimator $\widetilde{\theta}$ is **Cramér-Rao efficient** if it is unbiased for $\theta$ and $\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}]=\left(n ℐ _ {\theta}\right)^{-1}$.

**Note (addendum).** Mathematical completion: Requires $ℐ _ {\theta} \gt 0$ and $𝔼 _ {\theta}\Vert\widetilde{\theta}\Vert^{2} \lt \infty$. Under the regularity conditions of `Theorem 10.6`, the projection identity $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta} - \theta _ {0} - (nℐ _ {\theta})^{-1}S _ {n}(\theta _ {0})] = \mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta}] - (nℐ _ {\theta})^{-1}$ implies that an unbiased estimator $\widetilde{\theta}$ is Cramér-Rao efficient at $\theta _ {0}$ if and only if $\widetilde{\theta} - \theta _ {0} = (nℐ _ {\theta})^{-1}S _ {n}(\theta _ {0})$ $P _ {\theta _ {0}}$-almost surely; furthermore, an estimator $\widetilde{\theta}$ attains the Cramér-Rao lower bound uniformly across an open neighborhood $U \subseteq \Theta$ iff $\nabla _ {\theta}\log f _ {n}(X \mid \theta) = nℐ _ {\theta}(\theta)(\widetilde{\theta}(X) - \theta)$ a.e., which characterizes linear exponential families parameterized by their mean (Gourieroux, Monfort, and Trognon (1984, Definition 1), Gourieroux, Monfort, and Trognon (1984, Property 3)).

**Note.** Section 10.9 Cramér-Rao Lower Bound. Source passage: Ch_10/Ch_10.md, lines 668-668; manuscript p. 207.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)

---

### Definition (10.11 transformation Jacobian)

**Depends on:** none

**Statement.**
In this section we derive the Cramér-Rao bound for the transformation $\beta=h(\theta)$.
Set $𝑯=\frac{\partial}{\partial \theta} h\left(\theta _ {0}\right)^{\prime}$.

**Note (addendum).** Mathematical completion: For $\theta \in \Theta \subseteq ℝ^{m}$ with $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $h : \Theta \to ℝ^{\ell}$ Fréchet differentiable at $\theta _ {0}$, $𝑯 = \left.\frac{\partial}{\partial \theta}h(\theta)'\right\vert _ {\theta=\theta _ {0}}$ denotes the $m \times \ell$ transposed Jacobian matrix with $(j, k)$ entry $𝑯 _ {jk} = \frac{\partial h _ {k}}{\partial \theta _ {j}}(\theta _ {0})$, so $𝑯' = \left.\frac{\partial}{\partial \theta'}h(\theta)\right\vert _ {\theta=\theta _ {0}}$ is the standard $\ell \times m$ Jacobian matrix $Dh(\theta _ {0})$ and $n^{-1}𝑯'ℐ _ {\theta}^{-1}𝑯$ has dimension $\ell \times \ell$ (Bickel, Klaassen, Ritov, and Wellner (1993, Proposition 2.3.1)).

**Note.** The derivative is taken at the true parameter. Its transpose enters the lower bound in Theorem 10.7. Section 10.11 Cramér-Rao Bound for Functions of Parameters. Source passage: Ch_10/Ch_10.md, lines 748-749; manuscript p. 208.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739)

---

### Theorem 10.7

**Depends on:** Theorem 10.6, Definition (10.11 transformation Jacobian), Theorem 10.4, Theorem 2.10, Theorem 4.11

**Regime.** i.i.d. model, positive definite information, locally continuously differentiable transformation and unbiased transformed-parameter estimator, inherited: Theorem 10.6.

**Delivers.** Covariance lower bound for an unbiased estimator of a smooth parameter transformation.

**Statement.**
**Theorem 10.7** **Cramér-Rao Lower Bound for Transformations**. Assume the conditions of Theorem 10.6, $ℐ _ {\theta}\gt0$, and that $h(u)$ is continuously differentiable at $\theta _ {0}$. If $\widetilde{\beta}$ is an unbiased estimator of $\beta$ then $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq n^{-1} 𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯$.

**Proof.**
The proof is similar to that of Theorem 10.6. Let $\widetilde{\beta}=\widetilde{\beta}(X)$ be an unbiased estimator of $\beta$. Unbiasedness implies

$$
    h(\theta)=\beta=𝔼 _ {\theta}[\tilde{\beta}(X)]=\int \tilde{\beta}(x) f(x \mid \theta) d x .
$$

The vector derivative of the left side is

$$
    \frac{\partial}{\partial \theta^{\prime}} h(\theta)=𝑯^{\prime}
$$

and the vector derivative of the right side is

$$
    \frac{\partial}{\partial \theta^{\prime}} \int \widetilde{\beta}(x) f(x \mid \theta) d x=\int \widetilde{\beta}(x) \frac{\partial}{\partial \theta^{\prime}} \log f(x \mid \theta) f(x \mid \theta) d x .
$$

Evaluated at the true value this is

$$
    𝔼\left[\widetilde{\beta} S _ {n}\left(\theta _ {0}\right)^{\prime}\right]=𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right] .
$$

Setting the two derivatives equal we obtain

$$
    𝑯^{\prime}=𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right] .
$$

Post-multiply by $ℐ _ {\theta}^{-1} 𝑯$ to obtain

$$
    𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯=𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right] .
$$

For simplicity take the case of scalar $\beta$, in which case the above is a single equation. Applying the expectation (Theorem 2.10) and Cauchy-Schwarz (Theorem 4.11) inequalities

$$
    \begin{aligned}
    𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯 & =\left\vert 𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right]\right\vert \cr
    & \leq 𝔼\left\vert\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right\vert \cr
    & \leq\left(𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right)^{2}\right] 𝔼\left[\left(S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right)^{2}\right]\right)^{1 / 2} \cr
    & =(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}])^{1 / 2}\left(𝑯^{\prime} ℐ _ {\theta}^{-1} 𝔼\left[S _ {n}\left(\theta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right] ℐ _ {\theta}^{-1} 𝑯\right)^{1 / 2} \cr
    & =(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}])^{1 / 2}\left(n 𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯\right)^{1 / 2}
    \end{aligned}
$$

which implies

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq n^{-1} 𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯 .
$$

**Note (addendum).** Mathematical completion: Assume the regularity conditions of `Theorem 10.6`, $ℐ _ {\theta} \gt 0$, Fréchet differentiability of $h : \Theta \to ℝ^{\ell}$ at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ (continuity of $D h$ near $\theta _ {0}$ is not needed), $𝔼 _ {\theta _ {0}}\Vert\widetilde{\beta}(X)\Vert^{2} \lt \infty$, local unbiasedness $𝔼 _ {\theta}[\widetilde{\beta}(X)] = h(\theta)$ for all $\theta$ in an open neighborhood $U \subseteq \Theta$ of $\theta _ {0}$, and a joint envelope $\sup _ {\theta \in U}\Vert\widetilde{\beta}(x)\Vert\thinspace\Vert\nabla _ {\theta} f _ {n}(x \mid \theta)\Vert \le H _ {\beta}(x) \in L^{1}(\mu^{\otimes n})$ justifying `Theorem A.26` in differentiating $\int _ {𝒳^{n}} \widetilde{\beta}(x)f _ {n}(x \mid \theta)\thinspace d\mu^{\otimes n}(x) = h(\theta)$ at $\theta _ {0}$ (or DQM as in van der Vaart (1998, Theorem 7.2)) to obtain $𝔼 _ {\theta _ {0}}[(\widetilde{\beta} - \beta _ {0})S _ {n}(\theta _ {0})'] = 𝑯'$ where $\beta _ {0} = h(\theta _ {0})$. In the printed scalar proof ($\ell = 1$), dividing by $(n𝑯'ℐ _ {\theta}^{-1}𝑯)^{1/2}$ requires $𝑯 \ne 0$ (when $𝑯 = 0$, $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \ge 0$ holds trivially). For the omitted general vector case ${\ell \ge 1}$ (van der Vaart (1998, Theorem 7.2), Bickel, Klaassen, Ritov, and Wellner (1993, Proposition 2.4.1)), let $𝑽 _ {\beta} = \mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\beta}]$; since $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[S _ {n}(\theta _ {0})] = nℐ _ {\theta} \gt 0$, the $(\ell + m) \times (\ell + m)$ joint covariance matrix

$$
    \mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}\begin{pmatrix}\widetilde{\beta} - \beta _ {0} \cr S _ {n}(\theta _ {0})\end{pmatrix} = \begin{bmatrix}𝑽 _ {\beta} & 𝑯' \cr 𝑯 & nℐ _ {\theta}\end{bmatrix}
$$

is positive semidefinite. Pre- and post-multiplying by $[𝑰 _ {\ell} \mkern5mu \mkern5mu -n^{-1}𝑯'ℐ _ {\theta}^{-1}]$ and its transpose yields $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\beta} - \beta _ {0} - n^{-1}𝑯'ℐ _ {\theta}^{-1}S _ {n}(\theta _ {0})] = 𝑽 _ {\beta} - n^{-1}𝑯'ℐ _ {\theta}^{-1}𝑯 \ge 0$ for every ${\ell \ge 1}$ without division by zero, with equality iff $\widetilde{\beta} - \beta _ {0} = n^{-1}𝑯'ℐ _ {\theta}^{-1}S _ {n}(\theta _ {0})$ $P _ {\theta _ {0}}$-a.s. (the finite-sample counterpart of the efficient influence function $𝑯'ℐ _ {\theta}^{-1}S$ in Tsiatis (2006, Theorem 3.2) and Tsiatis (2006, Theorem 3.5)).

**Note.** Section 10.11 Cramér-Rao Bound for Functions of Parameters. Source passage: Ch_10/Ch_10.md, lines 751-751; proof lines 1258-1312; manuscript p. 208.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739) (2) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L868-L1194). Also: [`theorem_10_7`](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L752-L789)

---

### Theorem 10.8

**Depends on:** Definition 10.4, Definition (10.4 expected log density), Definition (10.4 average log likelihood), Theorem 18.2

**Regime.** i.i.d. sample, stated integrability bound, almost sure continuity, compact parameter space and unique population maximizer.

**Delivers.** Consistency of the MLE in probability.

**Statement.**
**Theorem 10.8** Assume

1. $X _ {i}$ are i.i.d.
2. $𝔼\vert\log f(X \mid \theta)\vert \leq G(X)$ and $𝔼[G(X)]\lt\infty$.
3. $\log f(X \mid \theta)$ is continuous in $\theta$ with probability one.
4. $\Theta$ is compact.
5. For all $\theta \neq \theta _ {0}, \ell(\theta)\lt\ell\left(\theta _ {0}\right)$.

Then $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as $n \rightarrow \infty$.

**Proof.**
The proof proceeds in three steps. First, we show that $\bar{\ell} _ {n}(\theta) \xrightarrow[p]{ } \ell(\theta)$ uniformly in $\theta$. Second, we show that $\ell(\widehat{\theta}) \xrightarrow[p]{ } \ell(\theta)$. Third, we show that this implies $\widehat{\theta} \xrightarrow[p]{ } \theta$.

We appeal to Theorem 18.2 of Chapter 18 setting $g(x, \theta)=\log f(x \mid \theta)$ whose assumptions (part (c)) are satisfied by those stated for Theorem 10.8. Theorem 18.2 implies

$$
    \sup _ {\theta \in \Theta}\left\Vert\bar{\ell} _ {n}(\theta)-\ell(\theta)\right\Vert \underset{p}{\longrightarrow} 0 . \qquad (10.6)
$$

That is the first step.

Since $\theta _ {0}$ maximizes $\ell(\theta), \ell\left(\theta _ {0}\right) \geq \ell(\widehat{\theta})$. Hence

$$
    \begin{aligned}
    0 & \leq \ell\left(\theta _ {0}\right)-\ell(\widehat{\theta}) \cr
    & =\ell\left(\theta _ {0}\right)-\bar{\ell} _ {n}\left(\theta _ {0}\right)+\bar{\ell} _ {n}(\widehat{\theta})-\ell(\widehat{\theta})+\bar{\ell} _ {n}\left(\theta _ {0}\right)-\bar{\ell} _ {n}(\widehat{\theta}) \cr
    & \leq \ell\left(\theta _ {0}\right)-\bar{\ell} _ {n}\left(\theta _ {0}\right)+\bar{\ell} _ {n}(\widehat{\theta})-\ell(\widehat{\theta}) \cr
    & \leq 2 \sup _ {\theta \in \Theta}\left\Vert\bar{\ell} _ {n}(\theta)-\ell(\theta)\right\Vert \cr
    & \underset{p}{\longrightarrow} 0 .
    \end{aligned}
$$

The second inequality uses the fact that $\widehat{\theta}$ maximizes $\bar{\ell} _ {n}(\theta)$ so $\bar{\ell} _ {n}\left(\theta _ {0}\right)-\bar{\ell} _ {n}(\widehat{\theta}) \leq 0$. The third inequality replaces the two pairwise comparisons by the supremum. The final convergence is (10.6). This is the second step.

The preceeding argument is illustrated in Figure 10.7. The figure displays the expected log density $\ell(\theta)$ and the average log-likelihood $\bar{\ell} _ {n}(\theta)$. The distances between the two functions at the true value $\theta _ {0}$ and the MLE $\widehat{\theta}$ are marked by the two dashed lines. The sum of these two lengths is greater than the vertical distance between $\ell\left(\theta _ {0}\right)$ and $\ell(\widehat{\theta})$, because the latter distance equals the sum of the two dashed lines plus the vertical height of the thick section of $\bar{\ell} _ {n}(\theta)$ (between $\theta _ {0}$ and $\widehat{\theta}$ ) which is positive since $\bar{\ell} _ {n}(\widehat{\theta}) \geq \bar{\ell} _ {n}\left(\theta _ {0}\right)$. The sum of these components converge to zero under (10.6). Hence $\ell(\widehat{\theta})$ converges to $\ell\left(\theta _ {0}\right)$.

In the third step of the proof we show $\widehat{\theta} \xrightarrow[p]{ } \theta$. Pick ${\epsilon\gt0}$. The fifth assumption implies that there is a ${\delta\gt0}$ such that $\left\Vert\theta _ {0}-\theta\right\Vert\gt\epsilon$ implies $\ell\left(\theta _ {0}\right)-\ell(\theta) \geq \delta$. This means that $\left\Vert\theta _ {0}-\widehat{\theta}\right\Vert\gt\epsilon$ implies $\ell\left(\theta _ {0}\right)-\ell(\widehat{\theta}) \geq \delta$. Hence

$$
    ℙ\left[\left\Vert\theta _ {0}-\widehat{\theta}\right\Vert\gt\epsilon\right] \leq ℙ\left[\ell\left(\theta _ {0}\right)-\ell(\widehat{\theta}) \geq \delta\right] .
$$

The right-hand-side converges to zero since $\ell(\widehat{\theta}) \xrightarrow[p]{ } \ell(\theta)$. Thus the left-hand-side converges to zero as well. Since $\epsilon$ is arbitrary this implies that $\widehat{\theta} \xrightarrow[p]{ } \theta$ as stated.

To illustrate, again examine Figure 10.7. We see $\ell(\widehat{\theta})$ marked on the graph of $\ell(\theta)$. Since $\ell(\widehat{\theta})$ converges to $\ell\left(\theta _ {0}\right)$ this means that $\ell(\widehat{\theta})$ slides up the graph of $\ell(\theta)$ towards the maximum. The only way for $\widehat{\theta}$ to not converge to $\theta _ {0}$ would be if the function $\ell(\theta)$ were flat at the maximum, and this is excluded by the assumption of a unique maximum.

**Note (printed slip).** Assumption 2 prints E&#124;log f(X ∣ θ)&#124; ≤ G(X); read &#124;log f(X ∣ θ)&#124; ≤ G(X), a pointwise integrable envelope.

**Note (printed slip).** In the proof's opening outline and third step, ℓ(θ̂) →p ℓ(θ) and θ̂ →p θ omit the subscript 0 on the limit; read ℓ(θ₀) and θ₀.

**Note (printed slip).** In the Figure 10.7 discussion, 'the sum of the two dashed lines plus the vertical height of the thick section' should read 'minus the vertical height of the thick section', matching the preceding decomposition.

**Note (addendum).** Mathematical completion: Assume $\theta _ {0} \in \Theta \subseteq ℝ^{m}$, $(x, \theta) \mapsto \log f(x \mid \theta)$ is measurable in $x$ for each $\theta \in \Theta$, and (correcting assumption 2) $\sup _ {\theta \in \Theta}\vert\log f(X \mid \theta)\vert \le G(X)$ with measurable $G \in L^{1}$ (Newey and McFadden (1994, Lemma 2.4), Newey and McFadden (1994, Theorem 2.5)). Together with assumptions 3 and 4, Jennrich (1969, Lemma 2) ensures $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\bar{\ell} _ {n}(\theta)$ is a.s. non-empty and admits a measurable selector $\widehat{\theta}$, though Step 2 holds for any approximate maximizer satisfying $\bar{\ell} _ {n}(\widehat{\theta}) \ge \bar{\ell} _ {n}(\theta _ {0}) - o _ {p}(1)$ (van der Vaart (1998, Theorem 5.7)); also read absolute-value bars $\vert\bar{\ell} _ {n}(\theta) - \ell(\theta)\vert$ for the norm bars on the scalar $\bar{\ell} _ {n} - \ell$. In Step 3 of the proof, assumption 5 ($\ell(\theta) \lt \ell(\theta _ {0})$ for $\theta \ne \theta _ {0}$) does *not* by itself imply the existence of a well-separation gap ${\delta \gt 0}$ (Newey and McFadden (1994, Theorem 2.1), `hansen_2022_econometrics :: Theorem 22.1`); this step uses assumptions 2, 3, 4, and 5 jointly (`hansen_2022_econometrics :: Theorem 22.2`, `hansen_2022_econometrics :: Theorem 22.3`). Specifically, for any sequence $\theta _ {k} \to \theta$ in $\Theta$, $\log f(X \mid \theta _ {k}) \to \log f(X \mid \theta)$ a.s. (assumption 3) and $\vert\log f(X \mid \theta _ {k})\vert \le G(X) \in L^{1}$ (assumption 2), so `Theorem A.26` implies $\ell(\theta _ {k}) \to \ell(\theta)$, proving continuity of $\ell : \Theta \to ℝ$. Given ${\epsilon \gt 0}$, replace the open complement $\lbrace\Vert\theta - \theta _ {0}\Vert \gt \epsilon\rbrace$ by the closed subset $K _ {\epsilon} := \lbrace\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \epsilon\rbrace$, which is compact inside compact $\Theta$ (assumption 4). If $K _ {\epsilon} = \emptyset$, $ℙ(\Vert\widehat{\theta} - \theta _ {0}\Vert \gt \epsilon) = 0$; if $K _ {\epsilon} \ne \emptyset$, continuity of $\ell$ on compact $K _ {\epsilon}$ guarantees by Weierstrass's extreme value theorem (Bass (2024, Proposition 1.2)) a maximizer $\theta^{\ast} \in K _ {\epsilon}$ with $\sup _ {\theta \in K _ {\epsilon}}\ell(\theta) = \ell(\theta^{\ast})$, and since $\Vert\theta^{\ast} - \theta _ {0}\Vert \ge \epsilon \gt 0$ implies $\theta^{\ast} \ne \theta _ {0}$, assumption 5 yields $\delta := \ell(\theta _ {0}) - \ell(\theta^{\ast}) \gt 0$ such that $\Vert\theta - \theta _ {0}\Vert \gt \epsilon \implies \theta \in K _ {\epsilon} \implies \ell(\theta _ {0}) - \ell(\theta) \ge \delta$. Under correct specification (`Definition 10.2`), assumption 5 holds automatically by `Theorem 10.2`. Note finally two classic relaxations: when $\Theta$ is convex (possibly unbounded) and $\theta \mapsto \log f(X \mid \theta)$ is concave, pointwise WLLN (`Theorem 7.4`) plus unique maximization at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ yields $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ *without* compactness or uniform envelopes (Newey and McFadden (1994, Theorem 2.7), used in `hansen_2022_econometrics :: Theorem 25.2`); and Wald's one-sided upper-semicontinuity condition $𝔼[\sup _ {\theta \in B}\log(f(X \mid \theta)/f(X \mid \theta _ {0}))] \lt \infty$ avoids two-sided $L^{1}$ domination (van der Vaart (1998, Theorem 5.14)).

**Note.** Section 10.12 Consistent Estimation. Source passage: Ch_10/Ch_10.md, lines 769-777; proof lines 1314-1348; manuscript p. 209.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L541-L570). Also: [`theorem_10_8_of_nonneg`](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L517-L539), [`theorem_10_8`](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L438-L462)

---

### Result (10.13 first-order likelihood expansion)

**Depends on:** Theorem 10.8, Definition (10.4 average log likelihood), Definition (10.7 likelihood score), Definition (10.7 likelihood Hessian)

**Regime.** Consistent MLE with a first-order condition and differentiable score in the classical Taylor argument, inherited: Theorem 10.8.

**Delivers.** First-order approximation to the centered, root-n scaled MLE in equation (10.1).

**Statement.**

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \simeq\left(-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right)^{-1}\left(\sqrt{n} \frac{\partial}{\partial \theta} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right) . \qquad (10.1)
$$

**Proof.**
The MLE $\widehat{\theta}$ maximizes the average log-likelihood $\bar{\ell} _ {n}(\theta)$ so satisfies the first order condition

$$
    0=\frac{\partial}{\partial \theta} \bar{\ell} _ {n}(\widehat{\theta}) .
$$

Since $\widehat{\theta}$ is consistent for $\theta _ {0}$ (Theorem 10.8) $\widehat{\theta}$ is close to $\theta _ {0}$ for $n$ sufficiently large. This permits us to make a first-order Taylor approximation of the above first-order condition about $\theta=\theta _ {0}$. For simplicity we will ignore the remainder terms. This Taylor expansion leads to the expression

$$
    0=\frac{\partial}{\partial \theta} \bar{\ell} _ {n}(\widehat{\theta}) \simeq \frac{\partial}{\partial \theta} \bar{\ell} _ {n}\left(\theta _ {0}\right)+\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \bar{\ell} _ {n}\left(\theta _ {0}\right)\left(\widehat{\theta}-\theta _ {0}\right)
$$

**Note (addendum).** Mathematical completion: To make the expansion exact on a high-probability event for $\theta \in \Theta \subseteq ℝ^{m}$, assume $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, an open convex ball $U = B(\theta _ {0}, r) \subseteq \Theta$ on which $f(X _ {i} \mid \theta) \gt 0$ and $\theta \mapsto \log f(X _ {i} \mid \theta)$ is $C^{2}$ a.s., and $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ so $ℙ(\widehat{\theta} \in U) \to 1$ (Newey and McFadden (1994, Theorem 3.1), van der Vaart (1998, Theorem 5.41)). On $\lbrace\widehat{\theta} \in U\rbrace$, `Result (10.7 score at an interior maximum)` gives $0 = \nabla _ {\theta}\bar{\ell} _ {n}(\widehat{\theta})$. When $m \gt 1$, the vector-valued map $\nabla _ {\theta}\bar{\ell} _ {n} : U \to ℝ^{m}$ does not in general admit a single mean-value point $\widetilde{\theta} _ {n}$ on the segment between $\theta _ {0}$ and $\widehat{\theta}$; instead, either apply `Theorem A.14` separately to each row $j \in \lbrace1, \dots, m\rbrace$ of $t \mapsto [\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0} + t(\widehat{\theta} - \theta _ {0}))] _ {j}$ on $[0, 1]$ to obtain $m$ row-specific segment points $\widetilde{\theta} _ {n,1}, \dots, \widetilde{\theta} _ {n,m}$ forming $\widetilde{ℋ} _ {n}$ with $j$-th row $-\frac{\partial}{\partial \theta'}[\nabla _ {\theta}\bar{\ell} _ {n}] _ {j}(\widetilde{\theta} _ {n,j})$, or apply `Theorem A.20` coordinatewise to obtain the symmetric integral-remainder Hessian $\widetilde{ℋ} _ {n} := \int _ {0}^{1}(-\nabla _ {\theta}^{2}\bar{\ell} _ {n}(\theta _ {0} + t(\widehat{\theta} - \theta _ {0})))\thinspace dt$. On $\lbrace\widehat{\theta} \in U\rbrace \cap \lbrace\det \widetilde{ℋ} _ {n} \ne 0\rbrace$, $0 = \sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}) - \widetilde{ℋ} _ {n}\sqrt{n}(\widehat{\theta} - \theta _ {0})$ rearranges exactly to $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = \widetilde{ℋ} _ {n}^{-1}(\sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}))$.

**Note.** The first-order condition and Taylor expansion immediately precede the rearrangement. The source explicitly sets remainder terms aside. Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 811-813; proof lines 797-807; manuscript p. 210.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L740-L1297)

---

### Result (10.13 classical MLE normal approximation)

**Depends on:** Result (10.13 first-order likelihood expansion), Theorem 10.4, Theorem 10.5, Theorem 8.5

**Regime.** Classical MLE expansion for i.i.d. mean-zero scores, Hessian convergence and information equality, inherited: Theorems 10.4, 10.5 and 10.8.

**Delivers.** A centered normal approximation with inverse Fisher information as asymptotic covariance.

**Statement.**
This shows that the MLE converges at rate $n^{-1 / 2}$, is asymptotically normal with no bias term, and has an asymptotic variance equal to the inverse Fisher information.

**Referenced equations:**

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \simeq\left(-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right)^{-1}\left(\sqrt{n} \frac{\partial}{\partial \theta} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right) . \qquad (10.1)
$$

**Proof.**
The term in the inverse equals

$$
    \frac{1}{n} \sum _ {i=1}^{n}-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \theta _ {0}\right) \xrightarrow[p]{ } 𝔼\left[-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \theta _ {0}\right)\right]=ℋ _ {\theta} .
$$

The second term in (10.1) equals

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℐ _ {\theta}\right)
$$

by the CLT since the vectors $\frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \theta _ {0}\right)$ are mean zero (Theorem 10.4), i.i.d., and have variance $ℐ _ {\theta}$. We deduce that

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \underset{d}{\longrightarrow} ℋ _ {\theta} \mathrm{N}\left(0, ℐ _ {\theta}\right)=\mathrm{N}\left(0, ℋ _ {\theta}^{-1} ℐ _ {\theta} ℋ _ {\theta}^{-1}\right)=\mathrm{N}\left(0, ℐ _ {\theta}^{-1}\right)
$$

where the final equality is the Information Equality (Theorem 10.5).

**Note (printed slip).** In the limiting-distribution display, H_θ N(0, I_θ) omits the inverse exponent; read H_θ⁻¹ N(0, I_θ).

**Note (addendum).** Mathematical completion: Completing the classical $C^{2}$ derivation (Newey and McFadden (1994, Theorem 3.3), van der Vaart (1998, Theorem 5.41)) requires controlling the intermediate Hessian $\widetilde{ℋ} _ {n}$ from `Result (10.13 first-order likelihood expansion)` rather than merely $-\nabla _ {\theta}^{2}\bar{\ell} _ {n}(\theta _ {0})$, and assuming $ℋ _ {\theta} \gt 0$ (nonsingular) and $𝔼\Vert S\Vert^{2} \lt \infty$. If $\theta \mapsto \log f(X \mid \theta)$ is $C^{2}$ a.s. on a compact ball $\overline{U} = \overline{B(\theta _ {0}, r)} \subseteq \mathop{\mathrm{int}}\nolimits(\Theta)$ with $𝔼[\sup _ {\theta \in \overline{U}}(\Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert + \Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert)] \lt \infty$, then `Theorem 18.2` (part (c)) and `Result (10.7 expected single-observation Hessian)` give $\sup _ {\theta \in \overline{U}}\Vert-\nabla _ {\theta}^{2}\bar{\ell} _ {n}(\theta) - ℋ _ {\theta}(\theta)\Vert \xrightarrow{p} 0$ with $ℋ _ {\theta}(\cdot)$ continuous on $\overline{U}$; since $\widehat{\theta} \xrightarrow{p} \theta _ {0}$, every row point $\widetilde{\theta} _ {n,j} \xrightarrow{p} \theta _ {0}$ and $\Vert\widetilde{ℋ} _ {n} - ℋ _ {\theta}\Vert \xrightarrow{p} 0$. Because $ℋ _ {\theta} \gt 0$ lies in the open set $\lbrace 𝑨 \in ℝ^{m \times m} : \det 𝑨 \ne 0\rbrace$, $ℙ(\det \widetilde{ℋ} _ {n} \ne 0 \text{ and } \widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\overline{U})) \to 1$ and `Theorem 7.7` gives $\widetilde{ℋ} _ {n}^{-1} \xrightarrow{p} ℋ _ {\theta}^{-1}$. Combining this with $\sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}) \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta})$ (`Theorem 8.5`) via `Theorem 8.6` and `Theorem 8.7` yields the asymptotically linear representation $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = ℋ _ {\theta}^{-1}\sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}) + o _ {p}(1)$ (Newey and McFadden (1994, Definition (asymptotic linearity and the influence function))), which under `Theorem 10.5` ($ℐ _ {\theta} = ℋ _ {\theta}$) has influence function $ℐ _ {\theta}^{-1}S$ and limit $\mathrm{N}(0, ℐ _ {\theta}^{-1})$. Here 'no bias term' and 'asymptotic variance $ℐ _ {\theta}^{-1}$' refer to the mean and covariance of the limiting Gaussian law, not finite-sample moments of $\sqrt{n}(\widehat{\theta} - \theta _ {0})$.

**Note.** The text applies the Hessian probability limit and the score CLT to equation (10.1). It calls this a sketch of the classical argument. Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 835-835; proof lines 815-833; manuscript p. 210.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L1299-L1436)

---

### Definition (10.13 expected Hessian function)

**Depends on:** Definition (10.4 expected log density), Definition 10.7

**Statement.**
Define

$$
    ℋ _ {\theta}(\theta)=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼[\log f(X \mid \theta)] . \qquad (10.2)
$$

Let $𝒩$ be a neighborhood of $\theta _ {0}$.

**Note (addendum).** Mathematical completion: Assumes $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and an open neighborhood $𝒩 \subseteq \mathop{\mathrm{int}}\nolimits(\Theta)$ of $\theta _ {0}$ on which $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$ is finite and twice differentiable, with $ℋ _ {\theta}(\theta _ {0}) = ℋ _ {\theta}$ matching `Definition 10.7` (here the subscript $\theta$ labels the parameter vector of differentiation while the parenthesized $\theta \in 𝒩$ is the evaluation point; compare $𝑸(\theta)$ in `hansen_2022_econometrics :: Definition (22.6 expected Hessian matrix)`).

**Note.** Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 838-844; manuscript p. 210.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 10.9

**Depends on:** Theorem 10.8, Definition (10.7 efficient score), Definition 10.6, Definition 10.7, Definition (10.13 expected Hessian function)

**Regime.** i.i.d. sample, finite second score moment, continuous expected Hessian, local Lipschitz score with square-integrable bound, positive Hessian, interior true value and information equality, inherited: Theorem 10.8.

**Delivers.** The centered, root-n scaled MLE converges in distribution to a normal law with inverse Fisher information as covariance.

**Statement.**
**Theorem 10.9** Assume the conditions of Theorem 10.8 hold, plus

1. $𝔼\left\Vert\frac{\partial}{\partial \theta} \log f\left(X \mid \theta _ {0}\right)\right\Vert^{2}\lt\infty$.

2. $ℋ _ {\theta}(\theta)$ is continuous in $\theta \in 𝒩$.
3. $\frac{\partial}{\partial \theta} \log f(X \mid \theta)$ is Lipschitz-continuous in $𝒩$, meaning that for all $\theta _ {1}, \theta _ {2} \in 𝒩$

$$
    \left\Vert\frac{\partial}{\partial \theta} \log f\left(x \mid \theta _ {1}\right)-\frac{\partial}{\partial \theta} \log f\left(x \mid \theta _ {1}\right)\right\Vert \leq B(x)\left\Vert\theta _ {1}-\theta _ {2}\right\Vert
$$

where $𝔼\left[B(X)^{2}\right]\lt\infty$.

4. $ℋ _ {\theta}\gt0$.
5. $\theta _ {0}$ is in the interior of $\Theta$.
6. $ℐ _ {\theta}=ℋ _ {\theta}$.

Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℐ _ {\theta}^{-1}\right) .
$$

**Proof.** Not proved in source. The book says: "The proof is deferred to the chapter on M-estimation in Econometrics."

**Note (printed slip).** In Assumption 3, the displayed Lipschitz bound prints log f(x ∣ θ₁) in both terms on the left-hand side; read log f(x ∣ θ₂) in the second term.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 10.9): Assume explicitly that on an open convex ball $U = B(\theta _ {0}, r) \subseteq 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ (using assumption 5), $f(X \mid \theta) \gt 0$ and $\theta \mapsto \log f(X \mid \theta)$ is differentiable on $U$ a.s. (or more generally $\sqrt{n}\bar{s} _ {n}(\widehat{\theta}) = o _ {p}(1)$ as in van der Vaart (1998, Theorem 5.21)), with measurable $B(X)$ in (corrected) assumption 3; compare the companion M-estimator proof in `hansen_2022_econometrics :: Theorem 22.4` and `hansen_2022_econometrics :: Theorem 22.5` (as well as the DQM specialization in van der Vaart (1998, Theorem 5.39) and classical $C^{2}$ specialization in Newey and McFadden (1994, Theorem 3.3)). Write $s(x, \theta) = \frac{\partial}{\partial \theta}\log f(x \mid \theta)$ and $\bar{s} _ {n}(\theta) = \frac{1}{n}\sum _ {i=1}^{n} s(X _ {i}, \theta)$. *Step 1 (Zero-mean score and population expansion)*: For all $\theta \in U$, assumptions 1 and 3 give $\Vert s(X, \theta)\Vert \le \Vert s(X, \theta _ {0})\Vert + r B(X) =: M(X)$ with $𝔼[M(X)^{2}] \le 2𝔼\Vert s(X, \theta _ {0})\Vert^{2} + 2r^{2}𝔼[B(X)^{2}] \lt \infty$, hence $M \in L^{1}$. By `Theorem A.14` and `Theorem A.26`, $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$ is differentiable on $U$ with $\nabla _ {\theta}\ell(\theta) = 𝔼[s(X, \theta)]$; since $\theta _ {0} \in U$ maximizes $\ell$ over $\Theta$ (`Theorem 10.8`), interior optimality yields $𝔼[s(X, \theta _ {0})] = \nabla _ {\theta}\ell(\theta _ {0}) = 0$. Moreover, since $-\frac{\partial}{\partial \theta'}\nabla _ {\theta}\ell(\theta) = ℋ _ {\theta}(\theta)$ is continuous on $U$ (assumption 2), `Theorem A.20` gives $\nabla _ {\theta}\ell(\theta) = -\left(\int _ {0}^{1}ℋ _ {\theta}(\theta _ {0} + t(\theta - \theta _ {0}))\thinspace dt\right)(\theta - \theta _ {0})$ for all $\theta \in U$. Setting $\overline{ℋ} _ {n} := \int _ {0}^{1}ℋ _ {\theta}(\theta _ {0} + t(\widehat{\theta} - \theta _ {0}))\thinspace dt$ on $\lbrace\widehat{\theta} \in U\rbrace$, $\Vert\overline{ℋ} _ {n} - ℋ _ {\theta}\Vert \le \sup _ {\Vert\theta - \theta _ {0}\Vert \le \Vert\widehat{\theta} - \theta _ {0}\Vert}\Vert ℋ _ {\theta}(\theta) - ℋ _ {\theta}(\theta _ {0})\Vert \xrightarrow{p} 0$ by $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ (`Theorem 10.8`) and continuity of $ℋ _ {\theta}(\cdot)$, so $\overline{ℋ} _ {n} \xrightarrow{p} ℋ _ {\theta} \gt 0$ (assumption 4). *Step 2 (Euclidean asymptotic equicontinuity of the score process)*: Restrict $\nu _ {n}(\theta) := \sqrt{n}(\bar{s} _ {n}(\theta) - \nabla _ {\theta}\ell(\theta))$ to the bounded compact ball $\overline{U _ {0}} = \overline{B(\theta _ {0}, r/2)} \subseteq U$. On $\overline{U _ {0}}$, $𝔼\Vert s(X, \theta _ {0})\Vert^{2} \lt \infty$ (assumption 1) and $\sup _ {\theta \in \overline{U _ {0}} : \Vert\theta - \theta _ {1}\Vert \lt \delta}\Vert s(X, \theta) - s(X, \theta _ {1})\Vert \le \delta B(X)$ with $(𝔼[B(X)^{2}])^{1/2} \lt \infty$ (assumption 3, i.e., `Definition 18.8`), so `Theorem 18.5` (Andrews (1994, Theorem 5)) yields $J _ {[]}(\delta, L _ {2}) \lt \infty$ and Euclidean asymptotic equicontinuity (`Definition 18.7`) of $\nu _ {n}$ on $\overline{U _ {0}}$; since $\widehat{\theta} \xrightarrow{p} \theta _ {0}$, $\nu _ {n}(\widehat{\theta}) - \nu _ {n}(\theta _ {0}) \xrightarrow{p} 0$. *Step 3 (Asymptotic linearity and Gaussian limit)*: On $E _ {n} := \lbrace\widehat{\theta} \in B(\theta _ {0}, r/2)\rbrace \cap \lbrace\det \overline{ℋ} _ {n} \ne 0\rbrace$ ($ℙ(E _ {n}) \to 1$), `Result (10.7 score at an interior maximum)` gives $\bar{s} _ {n}(\widehat{\theta}) = 0$, so $\nu _ {n}(\widehat{\theta}) = -\sqrt{n}\nabla _ {\theta}\ell(\widehat{\theta}) = \overline{ℋ} _ {n}\sqrt{n}(\widehat{\theta} - \theta _ {0})$ while $\nu _ {n}(\theta _ {0}) = \sqrt{n}\bar{s} _ {n}(\theta _ {0})$. Inverting $\overline{ℋ} _ {n}$ on $E _ {n}$ gives $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = \overline{ℋ} _ {n}^{-1}\sqrt{n}\bar{s} _ {n}(\theta _ {0}) + \overline{ℋ} _ {n}^{-1}(\nu _ {n}(\widehat{\theta}) - \nu _ {n}(\theta _ {0}))$. By `Theorem 7.7`, $\overline{ℋ} _ {n}^{-1} \xrightarrow{p} ℋ _ {\theta}^{-1}$; by `Theorem 8.5`, $\sqrt{n}\bar{s} _ {n}(\theta _ {0}) \xrightarrow{d} Z _ {S} \sim \mathrm{N}(0, ℐ _ {\theta})$; hence `Theorem 8.6` and `Theorem 8.7` yield $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} ℋ _ {\theta}^{-1}Z _ {S} \sim \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1}) = \mathrm{N}(0, ℐ _ {\theta}^{-1})$ by assumption 6. Omitting interiority (assumption 5) replaces the normal limit by projection of $Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$ onto the Bouligand tangent cone $T _ {\Theta}(\theta _ {0})$ in the $ℐ _ {\theta}$-inner product (Chernoff (1954, Theorem 2), van der Vaart (1998, Theorem 7.12), Andrews (1999, Theorem 3)): for $X _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(\theta _ {0}, 1)$ on $\Theta = [0, \infty)$ at $\theta _ {0} = 0$, $\widehat{\theta} = \max(\bar{X} _ {n}, 0)$ satisfies $\sqrt{n}(\widehat{\theta} - 0) \xrightarrow{d} \max(Z, 0)$ ($Z \sim \mathrm{N}(0, 1){}$), a censored half-normal distribution.

**Note.** The neighborhood and Hessian function are introduced immediately before the theorem. Section 10.13 also gives a classical Taylor sketch under different smoothness conditions. Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 846-863; manuscript p. 210-211.

**Note (references).** (1) Andrews, Donald W. K. (1999): “Estimation when a parameter is on a boundary,” *Econometrica*, 67, 1341-1383. · [DOI 10.1111/1468-0262.00082](https://doi.org/10.1111/1468-0262.00082) (2) Andrews, Donald W.K. (1994): “Empirical process methods in econometrics”, in *Handbook of Econometrics*, *Volume 4*, ch 37. Robert F. Engle and Daniel L. McFadden, eds., 2247-2294, Elsevier. · [DOI 10.1016/S1573-4412(05)80006-6](https://doi.org/10.1016/S1573-4412%2805%2980006-6) (3) Chernoff, Herman (1954): “On the distribution of the likelihood ratio,” *The Annals of Mathematical Statistics*, 25, 573-578. · [DOI 10.1214/aoms/1177728725](https://doi.org/10.1214/aoms/1177728725) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (5) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1584-L1638). Also: [`theorem_10_9`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L637-L692)

---

[Previous part](part_01.md) · [Next part](part_03.md)
