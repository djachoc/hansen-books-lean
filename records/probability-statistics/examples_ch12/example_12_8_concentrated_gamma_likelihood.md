[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.8 concentrated gamma likelihood)

**Depends on:** Result (12.8 principle of nested minimization), Definition (12.8 concentrated criterion)

**Statement.**
For example take the gamma distribution. It has the negative log-likelihood

$$
    f(\alpha, \beta)=n \log \Gamma(\alpha)+n \alpha \log (\beta)+(1-\alpha) \sum _ {i=1}^{n} \log \left(X _ {i}\right)+\sum _ {i=1}^{n} \frac{X _ {i}}{\beta} .
$$

The F.O.C. for $\beta$ is

$$
    0=\frac{n \alpha}{\widehat{\beta}}-\sum _ {i=1}^{n} \frac{X _ {i}}{\widehat{\beta}^{2}}
$$

which has solution

$$
    \widehat{\beta}(\alpha)=\frac{\bar{X} _ {n}}{\alpha} .
$$

This is a simple algebraic expression. Substitute this into the negative log-likelihood to find the concentrated function

$$
    f^{\ast}(\alpha)=f(\alpha, \widehat{\beta}(\alpha))=f\left(\alpha, \frac{\bar{X} _ {n}}{\alpha}\right)=n \log \Gamma(\alpha)+n \alpha \log \left(\frac{\bar{X} _ {n}}{\alpha}\right)+(1-\alpha) \sum _ {i=1}^{n} \log \left(X _ {i}\right)+n \alpha .
$$

The MLE $\widehat{\alpha}$ can be found by numerically minimizing $f^{\ast}(\alpha)$, which is a one-dimensional numerical search. Given $\widehat{\alpha}$ the MLE for $\beta$ is $\widehat{\beta}=\bar{X} _ {n} / \widehat{\alpha}$.

**Note (addendum).** Mathematical completion: Assume ${\alpha \gt 0}$, ${\beta \gt 0}$, and $X _ {i} \gt 0$ for all $i = 1, \dots, n$ (so $\bar{X} _ {n} \gt 0$). First, although $\beta \mapsto f(\alpha, \beta)$ is nonconvex for $\beta \gt 2\bar{X} _ {n}/\alpha$, $\frac{\partial}{\partial \beta}f(\alpha, \beta) = \frac{n\alpha}{\beta^{2}}(\beta - \frac{\bar{X} _ {n}}{\alpha})$ is strictly negative on $(0, \bar{X} _ {n}/\alpha)$ and strictly positive on $(\bar{X} _ {n}/\alpha, \infty)$, proving that $\widehat{\beta}(\alpha) = \bar{X} _ {n}/\alpha$ is the unique *global* minimizer on $(0, \infty)$ for every ${\alpha \gt 0}$. Second, setting $\Delta _ {n} := \log\bar{X} _ {n} - \frac{1}{n}\sum _ {i=1}^{n}\log X _ {i} \ge 0$ (non-negative by Jensen's inequality on the strictly concave function $\log$), the concentrated criterion $f^{\ast}(\alpha)$ on $(0, \infty)$ has $(f^{\ast})^{\prime}(\alpha) = n(\psi(\alpha) - \log\alpha + \Delta _ {n})$ and $(f^{\ast})^{\prime\prime}(\alpha) = n(\psi _ {1}(\alpha) - \alpha^{-1}) \gt 0$ (`Example (12.2 gamma likelihood derivatives)`), so $f^{\ast}(\alpha)$ is *globally strictly convex* on $(0, \infty)$. Since $\psi(\alpha) - \log\alpha = -\frac{1}{2\alpha} - \int _ {0}^{\infty}\frac{t - \lfloor t \rfloor - 1/2}{(\alpha + t)^{2}}\thinspace dt$ increases strictly from $-\infty$ (as ${\alpha \downarrow 0}$) to ${0}$ (as $\alpha \to \infty$), a finite MLE $(\widehat{\alpha}, \widehat{\beta}) \in (0, \infty)^{2}$ exists (and is unique) *if and only if* the $X _ {i}$ are not all identical ($\Delta _ {n} \gt 0$); if $X _ {1} = \dots = X _ {n} \gt 0$ ($\Delta _ {n} = 0$, e.g., $n = 1$), $(f^{\ast})^{\prime}(\alpha) \lt 0$ for all ${\alpha \gt 0}$ and $\inf _ {\alpha \gt 0}f^{\ast}(\alpha)$ is unattained as $\alpha \to \infty$.

**Note.** The sample mean is denoted by X̄ₙ. Section 3.17 introduces the gamma distribution. Section 12.8 Nested Minimization. Source passage: Ch_12/Ch_12.md, lines 734-758; manuscript p. 268.
