[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.13 sample-weight pseudo-true value)

**Depends on:** Definition (8.1 linear constraints), Definition (8.5 minimum distance estimator)

**Statement.**
The trick is to define the pseudo-true value

$$
    \beta _ {n}^{\ast}=\beta-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) . \qquad (8.39)
$$

**Note (addendum).** Mathematical completion: Defined on the event $\lbrace\widehat{𝑾} \gt 0\rbrace$ (which has probability tending to ${1}$ under `Assumption 8.2` when $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$), $\beta _ {n}^{\ast}$ satisfies $𝑹^{\prime}\beta _ {n}^{\ast} = 𝑹^{\prime}\beta - (𝒄^{\ast} - 𝒄) = 𝒄$ and equals the sample-weighted projection $\mathop{\mathrm{argmin}}\nolimits _ {b \in B}(b - \beta)^{\prime}\widehat{𝑾}(b - \beta)$. Whenever $\widehat{𝑾}$ is data-dependent and $𝒄^{\ast} \ne 𝒄$, $\beta _ {n}^{\ast}$ is a random vector satisfying $\beta _ {n}^{\ast} \xrightarrow{p} \beta _ {\mathrm{md}}^{\ast}$ (`Theorem 6.6`) with $\sqrt{n}(\beta _ {n}^{\ast} - \beta _ {\mathrm{md}}^{\ast}) = O _ {p}(1)$ whenever $\sqrt{n}(\widehat{𝑾} - 𝑾) = O _ {p}(1)$.

**Note.** The centering coefficient uses the sample weight. The true right-hand side is the c-star introduced at the beginning of Section 8.13. Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 848-852; manuscript p. 213.
