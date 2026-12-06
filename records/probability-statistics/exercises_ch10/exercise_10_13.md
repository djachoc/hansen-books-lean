[Probability and Statistics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.13

**Depends on:** Definition 10.5, Definition (10.7 likelihood score)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.13** Supose $X$ has density $f(x)$ and $Y=\mu+\sigma X$. You have a random sample $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$ from the distribution of $Y$.

(a) Find an expression for the density $f _ {Y}(y)$ of $Y$.
(b) Suppose $f(x)=C \exp (-a(x))$ for some known differentiable function $a(x)$ and some $C$. Find $C$. (Since $a(x)$ is not specified you cannot find an explicit answer but can express $C$ in terms of an integral.)
(c) Given the density from part (b) find the log-likelihood function for the sample $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$ as a function of the parameters $(\mu, \sigma)$.
(d) Find the pair of F.O.C. for the MLE $\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)$. (You do not need to solve for the estimators.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume scale positivity ${\sigma \gt 0}$ (so $Y = \mu + \sigma X$ is non-degenerate, $\mu$ and $\sigma$ are identified, and $\log \sigma$ is defined) with $(\mu, \sigma) \in ℝ \times (0, \infty)$, and in part (b) assume $a : ℝ \to ℝ$ satisfies $0 \lt \int _ {-\infty}^{\infty} \exp(-a(x))\thinspace dx \lt \infty$ so $C \gt 0$ normalizes $f$ on $ℝ$. Note also the parameterization shift between part (c), written in $(\mu, \sigma)$, and part (d), written for $(\widehat{\mu}, \widehat{\sigma}^{2})$: at any interior solution $\widehat{\sigma} \gt 0$, differentiating $\ell _ {n}$ with respect to $\sigma^{2}$ vs $\sigma$ multiplies the scale first-order condition by $\frac{d\sigma}{d(\sigma^{2})} = (2\sigma)^{-1} \gt 0$, yielding equivalent equations with $\widehat{\sigma}^{2} = (\widehat{\sigma})^{2}$ by `Theorem 10.3`.

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1418-1423; manuscript p. 224.
