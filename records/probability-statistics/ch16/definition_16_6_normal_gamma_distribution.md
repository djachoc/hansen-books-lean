[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.6 normal-gamma distribution)

**Depends on:** none

**Statement.**
The following hierarchical distribution is widely used in the Bayesian analysis of the normal sampling model.

$$
    \begin{gathered}
    X \mid \nu \sim \mathrm{\nobreakspace N}(\mu, 1 /(\lambda \nu)) \cr
    \nu \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta)
    \end{gathered}
$$

with parameters $(\mu, \lambda, \alpha, \beta)$. We write it as $(X, \nu) \sim \mathop{\mathrm{NormalGamma}}\nolimits(\mu, \lambda, \alpha, \beta)$.

The joint density of $(X, \nu)$ is

$$
    f(x, \nu \mid \mu, \lambda, \alpha, \beta)=\frac{\lambda^{1 / 2} \beta^{\alpha}}{\sqrt{2 \pi}} \nu^{\alpha-1 / 2} \exp (-\nu \beta) \exp \left(-\frac{\lambda \nu(X-\mu)^{2}}{2}\right) .
$$

**Note (printed slip).** The exponent prints uppercase $X$ where the density argument is lowercase $x$.

**Note (addendum).** The printed joint density has prefactor $\lambda^{1/2}\beta^\alpha/\sqrt{2\pi}$. Multiplying the two normalized densities in the hierarchy also gives a factor $1/\Gamma(\alpha)$, so the displayed expression is generally unnormalized.

**Note (addendum).** Mathematical completion: Requires location $\mu \in ℝ$ and strictly positive parameters ${\lambda \gt 0}$, ${\alpha \gt 0}$, and ${\beta \gt 0}$, with joint support $(x, \nu) \in ℝ \times (0, \infty)$ (setting $f(x, \nu \mid \mu, \lambda, \alpha, \beta) = 0$ for ${\nu \le 0}$). Under the chapter's shape-rate gamma convention $f(\nu) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\nu^{\alpha - 1}e^{-\beta\nu}$ (${\nu \gt 0}$; note `Definition (3.17 gamma distribution)` also writes $\beta$ as rate), multiplying by $f(x \mid \nu) = \frac{(\lambda\nu)^{1/2}}{\sqrt{2\pi}}e^{-\lambda\nu(x-\mu)^{2}/2}$ yields the normalized joint Lebesgue density $f(x, \nu \mid \mu, \lambda, \alpha, \beta) = \frac{\lambda^{1/2}\beta^{\alpha}}{\Gamma(\alpha)\sqrt{2\pi}}\nu^{\alpha - 1/2}\exp(-\nu[\beta + \frac{1}{2}\lambda(x-\mu)^{2}])$, which is nonnegative, jointly Borel measurable, and integrates to ${1}$ over $ℝ \times (0, \infty)$ by the Fubini-Tonelli theorem (Bass (2024, Theorem 11.3)).

**Note.** Section 16.6 Normal-Gamma Distribution. Source passage: Ch_16/Ch_16.md, lines 157-172; manuscript p. 320.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
