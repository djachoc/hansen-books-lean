[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.12 rescaled error)

**Depends on:** Definition (2.8 CEF error), Definition (2.12 conditional standard deviation)

**Statement.**
Given the conditional variance we can define a rescaled error

$$
    u=\frac{e}{\sigma(X)} . \qquad (2.11)
$$

**Note (addendum).** Mathematical completion: Defining $u = e/\sigma(X)$ requires strict positivity $\sigma(X) \gt 0$ $ℙ$-almost surely (i.e., $ℙ[\sigma^{2}(X) = 0] = 0$) in addition to $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$. On the $\sigma(X)$-measurable event $A _ {0} := \lbrace\sigma(X) = 0\rbrace$, `Theorem 2.13` gives $𝔼[\mathbb{1} _ {A _ {0}}e^{2}] = 𝔼[\mathbb{1} _ {A _ {0}}\sigma^{2}(X)] = 0$, forcing $e = 0$ $ℙ$-a.s. on $A _ {0}$ so $e/\sigma(X)$ takes the indeterminate form ${0}/0$ whenever $ℙ[A _ {0}] \gt 0$.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 599-603; manuscript p. 27.
