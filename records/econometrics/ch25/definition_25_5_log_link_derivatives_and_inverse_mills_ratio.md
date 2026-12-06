[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.5 log-link derivatives and inverse Mills ratio)

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 probit model), Definition (25.3 logit model)

**Statement.**
Define the first and (negative) second derivatives of the log distribution function: $h(x)=\frac{d}{d x} \log G(x)$ and $H(x)=-\frac{d^{2}}{d x^{2}} \log G(x)$. For the logit model these equal (See Exercise 25.5)

$$
    \begin{aligned}
    h _ {\text {logit }}(x) & =1-\Lambda(x) \cr
    H _ {\text {logit }}(x) & =\Lambda(x)(1-\Lambda(x))
    \end{aligned}
$$

and for the probit model (See Exercise 25.6)

$$
    \begin{aligned}
    & h _ {\text {probit }}(x)=\frac{\phi(x)}{\Phi(x)} \stackrel{\text { def }}{=} \lambda(x) \cr
    & H _ {\text {probit }}(x)=\lambda(x)(x+\lambda(x)) .
    \end{aligned}
$$

The function $\lambda(x)=\phi(x) / \Phi(x)$ is known as the **inverse Mills ratio**.

**Note (addendum).** Mathematical completion: To make `Theorem 25.3` and `Theorem 25.4` self-contained without relying on unverified `Exercise 25.5` or `Exercise 25.6`, let $G \in C^{2}(ℝ)$ satisfy $G \gt 0$ and $g = G^{\prime}$, so $h(x) = g(x)/G(x)$ and $H(x) = -h^{\prime}(x) = (g(x)^{2} - G(x)g^{\prime}(x))/G(x)^{2}$. For logit, $\Lambda(x) = (1 + e^{-x})^{-1}$ gives $\Lambda^{\prime}(x) = e^{-x}(1 + e^{-x})^{-2} = \Lambda(x)(1 - \Lambda(x))$, whence $h _ {\mathrm{logit}}(x) = \Lambda^{\prime}(x)/\Lambda(x) = 1 - \Lambda(x)$ and $H _ {\mathrm{logit}}(x) = -h _ {\mathrm{logit}}^{\prime}(x) = \Lambda^{\prime}(x) = \Lambda(x)(1 - \Lambda(x)) = \frac{1}{4} - (\Lambda(x) - \frac{1}{2})^{2} \in (0, 1/4] \subset (0, 1]$ with evenness $H _ {\mathrm{logit}}(-x) = H _ {\mathrm{logit}}(x)$. For probit, $\Phi^{\prime}(x) = \phi(x) \gt 0$ and $\phi^{\prime}(x) = -x\phi(x)$ give $h _ {\mathrm{probit}}(x) = \phi(x)/\Phi(x) = \lambda(x) \gt 0$ and, by the quotient rule, $\lambda^{\prime}(x) = (-x\phi(x)\Phi(x) - \phi(x)^{2})/\Phi(x)^{2} = -\lambda(x)(x + \lambda(x))$, whence $H _ {\mathrm{probit}}(x) = -\lambda^{\prime}(x) = \lambda(x)(x + \lambda(x)) \in (0, 1)$ (`hansen_2022_probabilitystatistics :: Theorem 5.7`, asymmetric since $\lim _ {x \to +\infty}H _ {\mathrm{probit}}(x) = 0$ while $\lim _ {x \to -\infty}H _ {\mathrm{probit}}(x) = 1$).

**Note.** Verification of the closed-form expressions for the logit and probit log-link derivatives is posed in Exercise 25.5 and Exercise 25.6 (both marked UNVERIFIED). Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 208-226; manuscript p. 816.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
