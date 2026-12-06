[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.9 Gaussian MLE first-order equations and equivalence to iterated SUR)

**Depends on:** Definition (11.7 SUR and iterated SUR estimators), Result (11.8 equivalence of SUR and OLS with common regressors), Definition (11.9 Gaussian maximum likelihood estimator), Theorem A.6

**Regime.** i.i.d. observations; Y = X_bar beta + e with e independent of regressors and e ~ N(0, Sigma), Sigma > 0.

**Delivers.** Coupled normal equations for (beta_hat_mle, Sigma_hat_mle), exact equivalence of Gaussian MLE and iterated SUR, and reduction to OLS under common regressors.

**Statement.**
Solving and making the substitution $\widehat{\Sigma}=\widehat{𝑺}^{-1}$ we obtain

$$
    \begin{gathered}
    \widehat{\beta} _ {\mathrm{mle}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \widehat{\Sigma}^{-1} Y _ {i}\right) \cr
    \widehat{\Sigma} _ {\mathrm{mle}}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)^{\prime} .
    \end{gathered}
$$

Notice that each equation refers to the other. Hence these are not closed-form expressions but can be solved via iteration. The solution is identical to the iterated SUR estimator. Thus the iterated SUR estimator is identical to MLE under normality.

Recall that the SUR estimator simplifies to OLS when the regressors are common across equations. The same occurs for the MLE. Thus when $\bar{X} _ {i}=𝑰 _ {m} \otimes X _ {i}^{\prime}$ we find that $\widehat{\beta} _ {\mathrm{mle}}=\widehat{\beta} _ {\mathrm{ols}}$ and $\widehat{\Sigma} _ {\mathrm{mle}}=\widehat{\Sigma} _ {\mathrm{ols}}$.

**Proof.**
The first order conditions are

$$
    0=\left.\frac{\partial}{\partial \beta} \ell _ {n}(\beta, 𝑺)\right\vert _ {\beta=\widehat{\beta}, 𝑺=\widehat{𝑺}}=\sum _ {i=1}^{n} \bar{X} _ {i} \widehat{𝑺}\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)
$$

and

$$
    0=\left.\frac{\partial}{\partial 𝑺} \ell _ {n}(\beta, \Sigma)\right\vert _ {\beta=\widehat{\beta}, 𝑺=\widehat{𝑺}}=\frac{n}{2} \widehat{𝑺}^{-1}-\frac{1}{2} \mathop{\mathrm{tr}}\nolimits\left(\sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i} \widehat{\beta}\right)^{\prime}\right) .
$$

The second equation uses the matrix results $\frac{\partial}{\partial 𝑺} \log (\mathop{\mathrm{det}}\nolimits(𝑺))=𝑺^{-1}$ and $\frac{\partial}{\partial 𝑩} \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩)=𝑨^{\prime}$ from Appendix A.20.

**Note (printed slip).** In the first-order condition with respect to $\beta$, the right-hand side is printed as $\sum _ {i=1}^{n}\bar{X} _ {i}\widehat{𝑺}\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)$; read $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{𝑺}\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)$.

**Note (printed slip).** In the first-order condition with respect to $𝑺$, the argument is printed as $\ell _ {n}(\beta,\Sigma)$ and the matrix sum is wrapped inside $\mathop{\mathrm{tr}}\nolimits(\cdot)$; read $\ell _ {n}(\beta,𝑺)$ and $-\frac{1}{2}\sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i}\widehat{\beta}\right)^{\prime}$ without $\mathop{\mathrm{tr}}\nolimits(\cdot)$ (differentiating $\mathop{\mathrm{tr}}\nolimits(𝑺\sum _ {i=1}^{n}e _ {i}e _ {i}^{\prime})$ with respect to $𝑺$ removes the trace).

**Note (addendum).** Mathematical completion (rigorous matrix differentials, global concentration over $𝑺 \gt 0$, and uniqueness analysis): Assume $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$ and $\widehat{\Sigma}(\beta) := \frac{1}{n}\sum _ {i=1}^{n}(Y _ {i} - \bar{X} _ {i}\beta)(Y _ {i} - \bar{X} _ {i}\beta)^{\prime} \gt 0$ for all $\beta \in ℝ^{\bar{k}}$. (1) *Symmetric matrix differentials*: Writing $\ell _ {n}(\beta, 𝑺) = -\frac{nm}{2}\log(2\pi) + \frac{n}{2}\log\det 𝑺 - \frac{n}{2}\mathop{\mathrm{tr}}\nolimits(𝑺\widehat{\Sigma}(\beta))$ on $ℝ^{\bar{k}} \times 𝒮 _ {++}^{m}$ and taking differentials for $(\mathrm{d}\beta, \mathrm{d}𝑺) \in ℝ^{\bar{k}} \times 𝒮^{m}$ ($\mathrm{d}𝑺^{\prime} = \mathrm{d}𝑺$) via $\mathrm{d}\log\det 𝑺 = \mathop{\mathrm{tr}}\nolimits(𝑺^{-1}\mathrm{d}𝑺)$ (Magnus and Neudecker (2019, Theorem 8.2); avoiding the off-diagonal symmetry $\text{factor-of-}{2}$ ambiguity in naive elementwise $\partial/\partial 𝑺$) gives $\mathrm{d}\ell _ {n}(\beta, 𝑺) = (\mathrm{d}\beta)^{\prime}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}𝑺(Y _ {i} - \bar{X} _ {i}\beta) + \frac{n}{2}\mathop{\mathrm{tr}}\nolimits((𝑺^{-1} - \widehat{\Sigma}(\beta))\mathrm{d}𝑺)$ (Magnus and Neudecker (2019, Theorem 15.1)). Because both $𝑺^{-1}$ and $\widehat{\Sigma}(\beta)$ are symmetric, $\mathop{\mathrm{tr}}\nolimits((𝑺^{-1} - \widehat{\Sigma}(\beta))\mathrm{d}𝑺) = 0$ for all $\mathrm{d}𝑺 \in 𝒮^{m}$ iff $𝑺^{-1} = \widehat{\Sigma}(\beta)$. (2) *Global maximization over* $𝑺 \in 𝒮 _ {++}^{m}$: For any fixed $\beta$ and any $𝑺 \in 𝒮 _ {++}^{m}$, let $\mu _ {1}, \dots, \mu _ {m} \gt 0$ be the eigenvalues of $\widehat{\Sigma}(\beta)^{1/2}𝑺\widehat{\Sigma}(\beta)^{1/2} \gt 0$; using $\log\mu _ {j} \le \mu _ {j} - 1$ with equality iff $\mu _ {j} = 1$ (an elementary consequence of the concavity of $\log$; Magnus and Neudecker (2019, Theorem 17.10)), $\ell _ {n}(\beta, 𝑺) - \ell _ {n}(\beta, \widehat{\Sigma}(\beta)^{-1}) = \frac{n}{2}\sum _ {j=1}^{m}(\log\mu _ {j} - \mu _ {j} + 1) \le 0$ with strict equality iff $𝑺 = \widehat{\Sigma}(\beta)^{-1}$, yielding the concentrated log-likelihood $\ell _ {n}^{c}(\beta) = -\frac{nm}{2}(\log(2\pi) + 1) - \frac{n}{2}\log\det\widehat{\Sigma}(\beta)$. (3) *Iterated SUR vs global MLE*: For each fixed $𝑺 \gt 0$, $\beta \mapsto \ell _ {n}(\beta, 𝑺)$ is strictly concave quadratic with unique maximizer $\widehat{\beta}(𝑺) = (\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}𝑺\bar{X} _ {i})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}𝑺Y _ {i})$, so alternating maximization (iterated SUR) satisfies $\ell _ {n}(\beta^{(t+1)}, 𝑺^{(t+1)}) \ge \ell _ {n}(\beta^{(t+1)}, 𝑺^{(t)}) \ge \ell _ {n}(\beta^{(t)}, 𝑺^{(t)})$ and its fixed points coincide with the stationary points of $\ell _ {n}^{c}(\beta)$ (Oberhofer and Kmenta (1974, Theorem 1); note that with distinct regressors across equations $\beta \mapsto \log\det\widehat{\Sigma}(\beta)$ can have multiple finite-sample local extrema, whereas under common regressors $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$ with $𝑿^{\prime}𝑿 \gt 0$ and $\widehat{\Sigma} _ {\mathrm{ols}} \gt 0$, $\widehat{\Sigma}(\beta) = \widehat{\Sigma} _ {\mathrm{ols}} + \frac{1}{n}(𝑩 - \widehat{𝑩} _ {\mathrm{ols}})^{\prime}𝑿^{\prime}𝑿(𝑩 - \widehat{𝑩} _ {\mathrm{ols}}) \ge \widehat{\Sigma} _ {\mathrm{ols}}$ in Loewner order implies $\det\widehat{\Sigma}(\beta) \ge \det\widehat{\Sigma} _ {\mathrm{ols}}$ with equality iff $𝑩 = \widehat{𝑩} _ {\mathrm{ols}}$, proving $(\widehat{\beta} _ {\mathrm{ols}}, \widehat{\Sigma} _ {\mathrm{ols}})$ is the *unique global* Gaussian MLE).

**Note.** Section 11.9 differentiates the parameterized Gaussian log-likelihood with respect to beta and S = Sigma^{-1} immediately before solving for (beta_hat_mle, Sigma_hat_mle). Section 11.9 Maximum Likelihood Estimator. Source passage: Ch_11/Ch_11.md, lines 609-620; proof lines 595-607; manuscript p. 316.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Oberhofer, Walter and Jan Kmenta (1974): “A general procedure for obtaining maximum likelihood estimates in generalized regression models,” *Econometrica*, 42, 579-590. · [DOI 10.2307/1911792](https://doi.org/10.2307/1911792)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L4780-L4926)
