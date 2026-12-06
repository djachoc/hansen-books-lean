[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.1

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.3 Schwarz Criterion and marginal likelihood)

**Regime.** Parametric likelihood model $f(y,\theta)$ with $K \times 1$ parameter $\theta$ satisfying standard maximum likelihood regularity conditions under a diffuse prior $\pi(\theta)$ as $n \to \infty$.

**Delivers.** Asymptotic expansion $-2\log p(Y) = -2\ell _ n(\widehat{\theta}) + K\log(n) + O(1)$ of the log marginal likelihood.

**Statement.**
**Theorem 28.1 Schwarz.** If the model $f(y, \theta)$ satisfies standard regularity conditions and the prior $\pi(\theta)$ is diffuse then

$$
    -2 \log p(Y)=-2 \ell _ {n}(\widehat{\theta})+K \log (n)+O(1)
$$

where the $O(1)$ term is bounded as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \begin{aligned}
    \mathop{\mathrm{SSE}}\nolimits(\beta) & =\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n}\left(X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) \cr
    & =n \widehat{\sigma}^{2}+J^{0}(\beta) \qquad (8.21)
    \end{aligned}
$$

**Proof.**
We establish the theorem under the simplifying assumptions of the normal linear regression model with a $K \times 1$ coefficient vector $\beta$ and known variance $\sigma^{2}$. The likelihood function is

$$
    L _ {n}(\beta)=\left(2 \pi \sigma^{2}\right)^{-n / 2} \exp \left(-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}\right) .
$$

Evaluated at the MLE $\widehat{\beta}$ this equals

$$
    L _ {n}(\widehat{\beta})=\left(2 \pi \sigma^{2}\right)^{-n / 2} \exp \left(-\frac{\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{2 \sigma^{2}}\right) . \qquad (28.32)
$$

Using (8.21) we can write

$$
    \begin{aligned}
    L _ {n}(\beta) & =\left(2 \pi \sigma^{2}\right)^{-n / 2} \exp \left(-\frac{1}{2 \sigma^{2}}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime} 𝑿^{\prime} 𝑿(\widehat{\beta}-\beta)\right)\right) \cr
    & =L _ {n}(\widehat{\beta}) \exp \left(-\frac{1}{2 \sigma^{2}}(\widehat{\beta}-\beta)^{\prime} 𝑿^{\prime} 𝑿(\widehat{\beta}-\beta)\right) .
    \end{aligned}
$$

For a diffuse prior $\pi(\beta)=C$ the marginal likelihood is

$$
    \begin{aligned}
    p(Y) & =L _ {n}(\widehat{\beta}) \int \exp \left(-\frac{1}{2 \sigma^{2}}(\widehat{\beta}-\beta)^{\prime} 𝑿^{\prime} 𝑿(\widehat{\beta}-\beta)\right) C d \beta \cr
    & =L _ {n}(\widehat{\beta}) n^{-K / 2}\left(2 \pi \sigma^{2}\right)^{K / 2} \mathop{\mathrm{det}}\nolimits\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)^{-1 / 2} C
    \end{aligned}
$$

where the final equality is the multivariate normal integral. Rewriting and taking logs

$$
    \begin{aligned}
    -2 \log p(Y) & =-2 \log L _ {n}(\widehat{\beta})+K \log n-K \log \left(2 \pi \sigma^{2}\right)+\log \mathop{\mathrm{det}}\nolimits\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)+\log C \cr
    & =-2 \ell _ {n}(\widehat{\beta})+K \log n+O(1) .
    \end{aligned}
$$

This is the theorem.

**Note (addendum).** Mathematical completion (printed Gaussian case and general Laplace-approximation proof of Schwarz (1978)): (1) *In the printed normal-regression proof*: finiteness of the Gaussian integral requires $\sigma^{2} \gt 0$, $C \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = K \le n$ ($𝑿^{\prime}𝑿 \gt 0$); taking $-2\log p(Y)$ yields $-2\log C$ rather than the printed $+\log C$, and boundedness of $\log\det(n^{-1}𝑿^{\prime}𝑿)$ requires $0 \lt \liminf _ {n\to\infty}\lambda _ {\min}(n^{-1}𝑿^{\prime}𝑿) \le \limsup _ {n\to\infty}\lambda _ {\max}(n^{-1}𝑿^{\prime}𝑿) \lt \infty$ (or $n^{-1}𝑿^{\prime}𝑿 \xrightarrow{p} 𝑸 _ {XX} \gt 0$, giving $O _ {p}(1)$ rather than deterministic $O(1){}$). (2) *General parametric MLE proof* (Schwarz (1978); cf. van der Vaart (1998, Theorem 10.1) and `hansen_2022_probabilitystatistics :: Theorem 16.2` for the posterior localization only, since both are Bernstein–von Mises results): Let $\Theta \subseteq ℝ^{K}$, assume $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ satisfies $\nabla\ell _ {n}(\widehat{\theta}) = 0$ w.p.a. 1, let $\pi$ be a proper prior ($\int _ {\Theta}\pi(\theta)\thinspace d\theta = 1$) continuous at $\theta _ {0}$ with $\pi(\theta _ {0}) \gt 0$, assume $\ell _ {n}$ is $C^{2}$ on $B(\theta _ {0}, 2\delta) \subset \Theta$ with $\sup _ {\Vert\theta - \theta _ {0}\Vert \le 2\delta}\Vert-n^{-1}\nabla^{2}\ell _ {n}(\theta) - 𝑯 _ {0}\Vert \xrightarrow{p} 0$ for $𝑯 _ {0} \gt 0$ ($\lambda _ {0} := \lambda _ {\min}(𝑯 _ {0}) \gt 0$), and assume outer likelihood separation $\sup _ {\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \delta/2}(\ell _ {n}(\theta) - \ell _ {n}(\widehat{\theta})) \le -n\varepsilon _ {\delta}$ w.p.a. 1 ($\varepsilon _ {\delta} \gt 0$). Splitting $p(Y) = \int _ {\Theta}e^{\ell _ {n}(\theta)}\pi(\theta)\thinspace d\theta$ at $B(\widehat{\theta}, \delta)$, on $\lbrace\Vert\widehat{\theta} - \theta _ {0}\Vert \lt \delta/2\rbrace$ the outer integral is at most $e^{\ell _ {n}(\widehat{\theta}) - n\varepsilon _ {\delta}}\int _ {\Theta}\pi(\theta)\thinspace d\theta = e^{\ell _ {n}(\widehat{\theta})}o _ {p}(n^{-K/2})$. On $B(\widehat{\theta}, \delta)$, substituting $\zeta = \sqrt{n}(\theta - \widehat{\theta})$ ($d\theta = n^{-K/2}\thinspace d\zeta$) and expanding around $\widehat{\theta}$ ($\nabla\ell _ {n}(\widehat{\theta}) = 0$) gives $\ell _ {n}(\widehat{\theta} + n^{-1/2}\zeta) - \ell _ {n}(\widehat{\theta}) = -\frac{1}{2}\zeta^{\prime}(-n^{-1}\nabla^{2}\ell _ {n}(\theta _ {n}^{\ast}))\zeta \xrightarrow{p} -\frac{1}{2}\zeta^{\prime}𝑯 _ {0}\zeta$, dominated w.p.a. 1 on $\lbrace\Vert\zeta\Vert \lt \delta\sqrt{n}\rbrace$ by $\bar{\pi}e^{-\lambda _ {0}\Vert\zeta\Vert^{2}/4} \in L^{1}(ℝ^{K})$, where $\bar{\pi} := \sup _ {\Vert\theta - \theta _ {0}\Vert \lt 2\delta}\pi(\theta) \lt \infty$ is assumed in addition (continuity at $\theta _ {0}$ alone does not bound $\pi$ on the whole ball). By the Dominated Convergence Theorem along a.s.-convergent subsequences, $\int _ {\Vert\zeta\Vert \lt \delta\sqrt{n}} e^{\ell _ {n}(\widehat{\theta} + n^{-1/2}\zeta) - \ell _ {n}(\widehat{\theta})}\pi(\widehat{\theta} + n^{-1/2}\zeta)\thinspace d\zeta \xrightarrow{p} \pi(\theta _ {0})(2\pi)^{K/2}\det(𝑯 _ {0})^{-1/2} \gt 0$, whence $-2\log p(Y) = -2\ell _ {n}(\widehat{\theta}) + K\log n - K\log(2\pi) + \log\det(𝑯 _ {0}) - 2\log\pi(\theta _ {0}) + o _ {p}(1) = -2\ell _ {n}(\widehat{\theta}) + K\log n + O _ {p}(1)$. Notice this fails if $\pi(\theta _ {0}) = 0$ or at singular points where $\det(𝑯 _ {0}) = 0$.

**Note.** The proof in Section 28.32 establishes the expansion in the special case of the normal linear regression model with known error variance $\sigma^2$ and constant improper prior $\pi(\beta)=C$. Section 28.3 Bayesian Information Criterion. Source passage: Ch_28/Ch_28.md, lines 115-121; proof lines 1555-1594; manuscript p. 872.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Schwarz, Gideon (1978): “Estimating the dimension of a model,” *The Annals of Statistics*, 6, 461-464. · [DOI 10.1214/aos/1176344136](https://doi.org/10.1214/aos/1176344136) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L421-L440). Proved: the approximation, given the curvature of the likelihood near its maximum and the concentration of the posterior there. Not proved: that standard regularity conditions give these inputs. Also: [`theorem_28_1_general`](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L360-L418), [`theorem_28_1`](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L298-L357)
