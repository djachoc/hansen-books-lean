[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.8 CEF error)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
The CEF error $e$ is defined as the difference between $Y$ and the CEF evaluated at $X$ :

$$
    e=Y-m(X) .
$$

By construction, this yields the formula

$$
    Y=m(X)+e . \qquad (2.9)
$$

In (2.9) it is useful to understand that the error $e$ is derived from the joint distribution of $(Y, X)$, and so its properties are derived from this construction.

**Note (addendum).** Mathematical completion: Requires $𝔼\vert Y\vert \lt \infty$ so that $m(X) = 𝔼[Y \mid X] \in L^{1}(ℙ)$ exists and is unique up to $ℙ$-null sets (`Theorem 2.13`), making $e = Y - m(X) \in L^{1}(ℙ)$ well-defined up to $ℙ$-almost sure equality and intrinsically indexed by the conditioning $\text{sub-}\sigma$-algebra $\sigma(X)$.

**Note.** Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 387-399; manuscript p. 22.
