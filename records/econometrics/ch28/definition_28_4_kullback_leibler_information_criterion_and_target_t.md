[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.4 Kullback-Leibler information criterion and target T)

**Depends on:** none

**Statement.**
The **Akaike Information Criterion (AIC)** was introduced by Akaike (1973). It is used to select the model whose estimated density is closest to the true density. It is designed for parametric models estimated by maximum likelihood.

Let $\widehat{f}(y)$ be an estimator of the unknown true density $g(y)$ of the observation vector $Y=\left(Y _ {1}, \ldots, Y _ {n}\right)$. For example, the normal linear regression estimate of $g(y)$ is $\widehat{f}(y)=\prod _ {i=1}^{n} \phi _ {\widehat{\sigma}}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right)$.

To measure the distance between the two densities $g$ and $\widehat{f}$ Akaike used the **Kullback-Leibler information criterion (KLIC)**

$$
    \mathop{\mathrm{KLIC}}\nolimits(g, f)=\int g(y) \log \left(\frac{g(y)}{f(y)}\right) d y .
$$

This is random as it depends on the estimator $\widehat{f}$. Akaike proposed the expected KLIC distance

$$
    𝔼[\mathop{\mathrm{KLIC}}\nolimits(g, \widehat{f})]=\int g(y) \log (g(y)) d y-𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.8)
$$

The first term in (28.8) does not depend on the model. So minimization of expected KLIC distance is minimization of the second term. Multiplied by 2 (similarly to the BIC) this is

$$
    T=-2 𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.9)
$$

The expectation is over the random estimator $\widehat{f}$.

An alternative interpretation is to notice that the integral in (28.9) is an expectation over $Y$ with respect to the true data density $g(y)$. Thus we can write (28.9) as

$$
    T=-2 𝔼[\log (\widehat{f}(\widetilde{Y}))] \qquad (28.10)
$$

where $\widetilde{Y}$ is an independent copy of $Y$. The key to understand this expression is that both the estimator $\widehat{f}$ and the evaluation points $\widetilde{Y}$ are random and independent. $T$ is the expected log-likelihood fit using the estimated model $\widehat{f}$ of an out-of-sample realization $\widetilde{Y}$. Thus $T$ can be interpreted as an expected predictive log likelihood. Models with low values of $T$ have good fit based on the out-of-sample log-likelihood.

**Note (addendum).** Mathematical completion: Let $g$ and $\widehat{f}$ be densities with respect to a common $\sigma$-finite measure $\mu$ on $(𝒴^{n}, 𝒜^{\otimes n})$. Finite well-posedness of (28.8)–(28.10) requires finite differential entropy $\int _ {𝒴^{n}} g(y)\vert\log g(y)\vert\thinspace d\mu(y) \lt \infty$, strict positivity $\widehat{f}(\widetilde{Y}) \gt 0$ $(P _ {Y} \otimes P _ {\widetilde{Y}})$-a.s. (if $P _ {\widetilde{Y}}(\lbrace\tilde{y} : \widehat{f}(\tilde{y}) = 0\rbrace) \gt 0$ with positive $P _ {Y}$-probability, then $𝔼[\mathop{\mathrm{KLIC}}\nolimits(g, \widehat{f})] = +\infty$ and $T = +\infty$), and integrability $𝔼\vert\log\widehat{f}(\widetilde{Y})\vert \lt \infty$ so Fubini's theorem justifies rewriting the iterated integral $-2𝔼 _ {Y}[\int g(\tilde{y})\log\widehat{f}(\tilde{y})\thinspace d\mu(\tilde{y})]$ in (28.9) as the joint expectation $-2𝔼 _ {Y,\widetilde{Y}}[\log\widehat{f}(\widetilde{Y})]$ in (28.10) for $\widetilde{Y} \stackrel{d}{=} Y$ independent of $Y$. Moreover, strict concavity of $\log$ implies $\mathop{\mathrm{KLIC}}\nolimits(g, f) \ge 0$ with equality if and only if $f = g$ $\mu$-a.e. (`hansen_2022_probabilitystatistics :: Theorem 10.2`).

**Note.** Defines the Kullback-Leibler information criterion $\mathop{\mathrm{KLIC}}\nolimits(g,f)$ (non-negative by Jensen's inequality), expected KLIC distance, and Akaike's out-of-sample predictive log-likelihood target $T$. Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 156-164, 183-203; manuscript p. 873-874.

**Note (references).** (1) Akaike, Hirotugu (1973). “Information theory and an extension of the maximum likelihood principle,” in B. Petrov and F. Csaki (editors), *Second International Symposium on Information Theory*, 267-281. Akademiai Kiado. · [Reprint DOI 10.1007/978-1-4612-1694-0_15](https://doi.org/10.1007/978-1-4612-1694-0_15) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
