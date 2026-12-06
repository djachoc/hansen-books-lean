[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.7

**Depends on:** Definition (15.7 positive-part James-Stein estimator), Definition (15.4 James-Stein estimator), Definition (15.2 weighted mean squared error), Theorem 15.4, Result (15.9 noncentral chi-square density recurrence), Theorem 5.23

**Regime.** Normal initial estimator with mean θ and covariance V, K > 2 and James-Stein coefficient K−2, inherited: Theorem 15.3.

**Delivers.** An exact positive-part MSE in terms of unadjusted MSE and chi-square distribution functions.

**Statement.**
**Theorem 15.7** Under the assumptions of Theorem 15.3

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]-2 K F _ {K}(K-2, \lambda)+K F _ {K+2}(K-2, \lambda)+\lambda F _ {K+4}(K-2, \lambda) \cr
    & +(K-2)^{2} \sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{F _ {K+2 i-2}(K-2)}{K+2 i-2}
    \end{aligned}
$$

where $F _ {r}(x)$ and $F _ {r}(x, \lambda)$ are the distribution functions of the central chi-square and non-central chi-square, respectively.

**Referenced equations:**

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

**Proof.**
It will be convenient to denote $Q _ {K}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta} \sim \chi _ {K}^{2}(\lambda)$. The estimator can be written as

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\frac{(K-2)}{Q _ {K}} \widehat{\theta}-h(\widehat{\theta})
$$

where

$$
    h(x)=x\left(1-\frac{(K-2)}{x^{\prime} 𝑽^{-1} x}\right) \mathbb{1}\left\lbrace x^{\prime} 𝑽^{-1} x\lt K-2\right\rbrace .
$$

Observe that

$$
    \begin{aligned}
    \mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} h(x)^{\prime}\right) & =\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\left(1-\frac{K-2}{x^{\prime} 𝑽^{-1} x}\right)-2\left(\frac{K-2}{\left(x^{\prime} 𝑽^{-1} x\right)^{2}}\right) 𝑽^{-1} x x^{\prime}\right) \mathbb{1}\left\lbrace x^{\prime} 𝑽^{-1} x\lt K-2\right\rbrace \cr
    & =\left(K-\frac{(K-2)^{2}}{x^{\prime} 𝑽^{-1} x}\right) \mathbb{1}\left\lbrace x^{\prime} 𝑽^{-1} x\lt K-2\right\rbrace .
    \end{aligned}
$$

Using these expressions, the definition of $\widetilde{\theta}$, and expanding the quadratic,

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =𝔼\left[(\widetilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\widetilde{\theta}-\theta)\right] \cr
    & +𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] \cr
    & +𝔼\left[\frac{2(K-2)}{Q _ {K}} \widehat{\theta}^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] \cr
    & -2 𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right] .
    \end{aligned}
$$

We evaluate the four terms. We have

$$
    \begin{aligned}
    𝔼\left[(\tilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\tilde{\theta}-\theta)\right] & =\mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] \cr
    𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] & =𝔼\left[\left(Q _ {K}-2(K-2)+\frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right] \cr
    𝔼\left[\frac{2(K-2)}{Q _ {K}} \widehat{\theta}^{\prime} 𝑽^{-1} h(\widehat{\theta})\right] & =𝔼\left[\left(2(K-2)-2 \frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right] \cr
    𝔼\left[h(\widehat{\theta})^{\prime} 𝑽^{-1}(\widehat{\theta}-\theta)\right] & =𝔼\left[\left(K-\frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right]
    \end{aligned}
$$

the last using Stein’s Lemma. Summing we find

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =\mathop{\mathrm{mse}}\nolimits[\tilde{\theta}]-𝔼\left[\left(2 K-Q _ {K}-\frac{(K-2)^{2}}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace\right] \cr
    & =\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]-2 K F _ {K}(K-2, \lambda)+\int _ {0}^{K-2} x f _ {K}(x, \lambda) d x+(K-2)^{2} \int _ {0}^{K-2} x^{-1} f _ {K}(x, \lambda) d x . \qquad (15.11)
    \end{aligned}
$$

By manipulating the definition of the non-central chi-square density (3.4) we can show the identity

$$
    f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda) . \qquad (15.12)
$$

This allows us to calculate that

$$
    \begin{aligned}
    \int _ {0}^{K-2} x f _ {K}(x, \lambda) d x & =K \int _ {0}^{K-2} f _ {K+2}(x, \lambda) d x+\lambda \int _ {0}^{K-2} f _ {K+4}(x, \lambda) d x \cr
    & =K F _ {K+2}(K-2, \lambda)+\lambda F _ {K+4}(K-2, \lambda) .
    \end{aligned}
$$

Writing out the non-central chi-square density (3.4) and applying (15.12) with $\lambda=0$ we calculate that

$$
    \begin{aligned}
    \int _ {0}^{K-2} x^{-1} f _ {K}(x, \lambda) d x & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \int _ {0}^{K-2} x^{-1} f _ {K+2 i}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{1}{K+2 i-2} \int _ {0}^{K-2} f _ {K+2 i-2}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{F _ {K+2 i-2}(K-2)}{K+2 i-2} .
    \end{aligned}
$$

Together we have shown that

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right] & =\mathop{\mathrm{mse}}\nolimits[\tilde{\theta}]-2 K F _ {K}(K-2, \lambda)+K F _ {K+2}(K-2, \lambda)+\lambda F _ {K+4}(K-2, \lambda) \cr
    & +(K-2)^{2} \sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \frac{F _ {K+2 i-2}(K-2)}{K+2 i-2}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** In the proof, the display for $\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} h(x)^{\prime}\right)$ prints the second term inside the trace with a minus sign, $-2\left(\frac{K-2}{\left(x^{\prime} 𝑽^{-1} x\right)^{2}}\right) 𝑽^{-1} x x^{\prime}$. Differentiating $h$ gives that term with a plus sign, and it is the plus sign that yields the second line of the display, $K-(K-2)^{2} /(x^{\prime} 𝑽^{-1} x)$.

**Note (addendum).** Mathematical completion: Two analytical steps in the exact positive-part risk derivation (cf. Judge and Bock (1978, Theorem 8.3.1); Egerton and Laycock (1982); companion `hansen_2022_econometrics :: Theorem 28.13` and `hansen_2022_econometrics :: Theorem 28.17`) require justification under $𝑽 \gt 0$ and $K \gt 2$ (alongside restoring $+2(\frac{K - 2}{(x^{\prime}𝑽^{-1}x)^{2}})𝑽^{-1}xx^{\prime}$ noted in the printed slip): (1) *Applying Stein's Lemma (`Theorem 15.4`) to* $h(x) = x(1 - (K - 2)/(x^{\prime}𝑽^{-1}x))\mathbb{1}\lbrace x^{\prime}𝑽^{-1}x \lt K - 2\rbrace$: Differentiating inside an indicator $\mathbb{1}\lbrace x^{\prime}𝑽^{-1}x \lt c\rbrace$ fails in general because a jump across $\lbrace x^{\prime}𝑽^{-1}x = c\rbrace$ adds a surface boundary integral (contrast the discontinuous post-model-selection estimator in `hansen_2022_econometrics :: Theorem 28.10`). Here no boundary term appears only because the factor $1 - (K - 2)/(x^{\prime}𝑽^{-1}x)$ vanishes on $\lbrace x^{\prime}𝑽^{-1}x = K - 2\rbrace$, making $h(x) = -x((K - 2)/(x^{\prime}𝑽^{-1}x) - 1) _ {+}$ continuous across the ellipsoid $\lbrace x^{\prime}𝑽^{-1}x = K - 2\rbrace$. To handle both the kink on that ellipsoid and the pole at $x = 0$, define $h _ {\epsilon}(x) = -x((K - 2)/(x^{\prime}𝑽^{-1}x + \epsilon) - 1) _ {+}$ for $0 \lt \epsilon \lt K - 2$. Then $h _ {\epsilon}$ is globally Lipschitz with compact support $\lbrace x^{\prime}𝑽^{-1}x \le K - 2 - \epsilon\rbrace$, so `Theorem 15.4` (Tsybakov (2009, Lemma 3.6)) applies directly to $h _ {\epsilon}$ with weak divergence $\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}h _ {\epsilon}(x)^{\prime}) = [K(1 - \frac{K - 2}{q + \epsilon}) + \frac{2(K - 2)q}{(q + \epsilon)^{2}}]\mathbb{1}\lbrace q \lt K - 2 - \epsilon\rbrace$ where $q = x^{\prime}𝑽^{-1}x$. Since $\vert h _ {\epsilon}(\widehat{\theta})^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)\vert \le (K - 2)Q _ {K}^{-1/2}\Vert 𝑽^{-1/2}(\widehat{\theta} - \theta)\Vert \in L^{1}$, $ℙ[Q _ {K} = K - 2] = 0$, and $\vert\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}h _ {\epsilon}(\widehat{\theta})^{\prime})\vert \le K + (K + 2)(K - 2)/Q _ {K} \in L^{1}$ for $K \gt 2$, the Dominated Convergence Theorem (`Theorem A.26`; Bass (2024, Theorem 7.9)) as ${\epsilon \downarrow 0}$ yields $𝔼[h(\widehat{\theta})^{\prime}𝑽^{-1}(\widehat{\theta} - \theta)] = 𝔼[(K - (K - 2)^{2}/Q _ {K})\mathbb{1}\lbrace Q _ {K} \lt K - 2\rbrace]$. (2) *Series integration on* $(0, K - 2)$: Interchanging $\int _ {0}^{K-2}$ and $\sum _ {i=0}^{\infty}$ holds by Bass (2024, Proposition 7.6) / `Theorem A.25` applied to the increasing partial sums of the nonnegative summands, and applying `Result (15.9 noncentral chi-square density recurrence)` (15.12) at $\lambda = 0$ with degree of freedom $K + 2i - 2 \gt 0$ (valid for all $i \ge 0$ since $K \gt 2$) yields $x^{-1}f _ {K+2i}(x) = (K + 2i - 2)^{-1}f _ {K+2i-2}(x)$.

**Note.** Section 15.5 identifies λ = θ′V⁻¹θ as the noncentrality of the quadratic form. Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 239-248; proof lines 352-438; manuscript p. 310.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Egerton, M. F. and P. J. Laycock (1982): “An explicit formula for the risk of James-Stein estimators,” *Canadian Journal of Statistics*, 10, 199-205. · [DOI 10.2307/3556182](https://doi.org/10.2307/3556182) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Judge, George G. and M. E. Bock (1978): *The Statistical Implications of Pre-Test and Stein-Rule Estimators in Econometrics*, North-Holland. · [ISBN 0-7204-0729-X](https://openlibrary.org/isbn/072040729X) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/PositivePartExactRisk.lean#L618-L650). Also: [`theorem_15_7_part_a`](../../../lean/Hansen_PSE/Ch15/PositivePartExactRisk.lean#L44-L246), [`theorem_15_7_part_b`](../../../lean/Hansen_PSE/Ch15/PositivePartExactRisk.lean#L330-L616)
