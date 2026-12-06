[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.5 global concavity of probit and logit log-likelihoods)

**Depends on:** Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian)

**Regime.** sample {(Y_i, X_i) : i = 1, ..., n} with Y_i in {0, 1}; log-concave link G (including probit and logit)

**Delivers.** positivity of H_logit(x) and H_probit(x), global concavity of the sample probit and logit log-likelihoods, and uniqueness of the MLEs

**Statement.**
Examining (25.7) we can see that $H(x)\gt0$ implies that $ℋ _ {n}(\beta)\gt0$ globally in $\beta$. This in turn implies that the log-likelihood $\ell _ {n}(\beta)$ is globally concave. Since both $H _ {\text {logit }}(x)\gt0$ and $H _ {\text {probit }}(x)\gt0$ we deduce that the probit and logit log likelihood functions $\ell _ {n}^{\text {probit }}(\beta)$ and $\ell _ {n}^{\text {logit }}(\beta)$ are globally concave in $\beta$.

Since the probit and logit log-likelihoods are globally concave $\widehat{\beta}^{\text {probit }}$ and $\widehat{\beta}^{\text {logit }}$ are unique. There is no explicit solution so they need to be found numerically. As the log likelihoods are smooth, concave, with known first and second derivatives, numerical optimization is straightforward.

**Referenced equations:**

$$
    \begin{aligned}
    ℋ _ {n}(\beta) & =-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta)=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} H\left(Z _ {i}^{\prime} \beta\right) . \qquad (25.7)
    \end{aligned}
$$

**Proof.**
Both the logit and probit have the property that $H(x)\gt0$. This is easily seen for the logit case because it is the product of the distribution function and its complement, but less so for the probit case. Here we make use of a convenient property of **log concave** ${ }^{3}$ functions: if a density $f(x)$ is log concave then the distribution function $F(x)$ is log concave. The standard normal density $\phi(x)$ is log concave ${ }^{4}$, implying that $\Phi(x)$ is log concave, implying $H _ {\text {probit }}(x)\gt0$ as desired.

**Note (printed slip).** Footnote 4 prints $\log \phi(x) = -\log(2\pi) - x^2/2$; read $\log \phi(x) = -\frac{1}{2}\log(2\pi) - x^2/2$.

**Note (addendum).** Mathematical completion: Three refinements are required for Lean 4 rigor: (1) *Strict log-concavity of* $\Phi$: In general, log-concavity of a density $f$ implies weak log-concavity of $F$ (Bagnoli and Bergstrom (2005, Theorem 1)); to prove strict positivity $H(x) \gt 0$ on $ℝ$ when $f \in C^{1}(ℝ)$ satisfies $f \gt 0$, $\lim _ {u \to -\infty}f(u) = 0$, and $(\log f)^{\prime} = f^{\prime}/f$ strictly decreasing (for $\phi$, $(\log\phi)^{\prime}(u) = -u$ has derivative $-1 \lt 0$), observe that for all $u \lt x$, $f^{\prime}(u)/f(u) \gt f^{\prime}(x)/f(x) \implies f^{\prime}(u) \gt \frac{f^{\prime}(x)}{f(x)}f(u)$, and integrating over $u \in (-\infty, x)$ gives $f(x) \gt \frac{f^{\prime}(x)}{f(x)}F(x)$, hence $H(x) = (f(x)^{2} - F(x)f^{\prime}(x))/F(x)^{2} \gt 0$ (equivalently for probit, $H _ {\mathrm{probit}}(x) = 1 - \mathop{\mathrm{var}}\nolimits[U \mid U \lt x] \in (0, 1)$ for $U \sim \mathrm{N}(0, 1)$ by `hansen_2022_probabilitystatistics :: Theorem 5.8`). (2) *Missing rank condition for* $ℋ _ {n}(\beta) \gt 0$: For $c \in ℝ^{k}$, $c^{\prime}ℋ _ {n}(\beta)c = \sum _ {i=1}^{n}(X _ {i}^{\prime}c)^{2}H(Z _ {i}^{\prime}\beta)$, so $H \gt 0$ alone implies only positive semidefiniteness $ℋ _ {n}(\beta) \ge 0$ (global weak concavity of $\ell _ {n}$); strict positive definiteness $ℋ _ {n}(\beta) \gt 0$ (and strict concavity of $\ell _ {n}$ via $\frac{d^{2}}{dt^{2}}\ell _ {n}((1-t)\beta _ {1} + t\beta _ {2}) \lt 0$) holds if and only if $𝑿 = [X _ {1}, \dots, X _ {n}]^{\prime}$ has full column rank $k$ ($\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$; if $X _ {i1} = X _ {i2}$, $\ell _ {n}$ is flat along $(1, -1, 0, \dots, 0)^{\prime}$ and maximizers are non-unique). (3) *Uniqueness vs finite existence*: Strict concavity implies at most one maximizer in $ℝ^{k}$, not existence; under $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, a unique finite MLE $\widehat{\beta} \in ℝ^{k}$ exists if and only if there is no $\gamma^{\ast} \in ℝ^{k} \setminus \lbrace0\rbrace$ with $Z _ {i}^{\prime}\gamma^{\ast} \ge 0$ for all $i = 1, \dots, n$ (Correia, Guimarães, and Zylkin (2026, Proposition 1): if no such $\gamma^{\ast}$ exists, then for every unit vector $\gamma$ some $Z _ {i _ {0}}^{\prime}\gamma \lt 0$, so $\sup _ {\Vert\gamma\Vert=1}\ell _ {n}(t\gamma) \le \max _ {\Vert\gamma\Vert=1}\min _ {i}\log G(tZ _ {i}^{\prime}\gamma) \to -\infty$ as $t \to +\infty$, making $-\ell _ {n}$ coercive).

**Note.** The log-concavity argument establishing $H _ {\text{logit}}(x) \gt 0$ and $H _ {\text{probit}}(x) \gt 0$ precedes the score and Hessian displays in Section 25.5. Footnote 3 defines a function $f(x)$ to be log concave if $\log f(x)$ is concave. Verification of (25.6)-(25.7) and global concavity is posed in Exercise 25.7 (marked UNVERIFIED). Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 244-244, 255-255; proof lines 228-228; manuscript p. 816-817.

**Note (references).** (1) Bagnoli, Mark and Ted Bergstrom (2005): “Log-concave probability and its applications,” *Economic Theory*, 26, 445-469. · [DOI 10.1007/s00199-004-0514-4](https://doi.org/10.1007/s00199-004-0514-4) (2) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L252-L314). Also: [`result_25_5_global_concavity_probit_logit_derivatives`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L318-L328)
