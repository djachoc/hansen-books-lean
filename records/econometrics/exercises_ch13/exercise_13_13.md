[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.13

**Depends on:** Definition (13.21 GMM overidentification statistic), Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.13** Take the linear model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0$. Consider the GMM estimator $\widehat{\beta}$ of $\beta$. Let $J=n \bar{g} _ {n}(\widehat{\beta})^{\prime} \widehat{\Omega}^{-1} \bar{g} _ {n}(\widehat{\beta})$ denote the test of overidentifying restrictions. Show that $J \xrightarrow[d]{ } \chi _ {\ell-k}^{2}$ as $n \rightarrow \infty$ by demonstrating each of the following.

(a) Since ${\Omega\gt0}$, we can write $\Omega^{-1}=𝑪 𝑪^{\prime}$ and $\Omega=𝑪^{\prime-1} 𝑪^{-1}$ for some matrix $𝑪$.
(b) $J=n\left(𝑪^{\prime} \bar{g} _ {n}(\widehat{\beta})\right)^{\prime}\left(𝑪^{\prime} \widehat{\Omega} 𝑪\right)^{-1} 𝑪^{\prime} \bar{g} _ {n}(\widehat{\beta})$.
(c) $𝑪^{\prime} \bar{g} _ {n}(\widehat{\beta})=𝑫 _ {n} 𝑪^{\prime} \bar{g} _ {n}(\beta)$ where $\bar{g} _ {n}(\beta)=\frac{1}{n} 𝒁^{\prime} 𝒆$ and

$$
    𝑫 _ {n}=𝑰 _ {\ell}-𝑪^{\prime}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1} 𝑪^{\prime-1} .
$$

(d) $𝑫 _ {n} \underset{p}{\longrightarrow} 𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}$ where $𝑹=𝑪^{\prime} 𝔼\left[Z X^{\prime}\right]$.
(e) $n^{1 / 2} 𝑪^{\prime} \bar{g} _ {n}(\beta) \xrightarrow[d]{ } u \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {\ell}\right)$.
(f) $J \underset{d}{\longrightarrow} u^{\prime}\left(𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}\right) u$.
(g) $u^{\prime}\left(𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}\right) u \sim \chi _ {\ell-k}^{2}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: $𝑰 _ {\ell}-𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}$ is a projection matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfy `Assumption 12.2` (i.i.d., finite fourth moments, $𝔼[Z e] = 0$, $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$), strict overidentification $\ell \gt k$ (so $\ell - k \ge 1$ in part (g)), and that $\widehat{\beta}$ in part (c) is the efficient GMM estimator $\widehat{\beta} = (𝑿^{\prime}𝒁\widehat{\Omega}^{-1}𝒁^{\prime}𝑿)^{-1}(𝑿^{\prime}𝒁\widehat{\Omega}^{-1}𝒁^{\prime}𝒀)$ built with the *same* consistent matrix $\widehat{\Omega} \xrightarrow{p} \Omega$ used in $J$ (with nonsingular $𝑪 \in ℝ^{\ell \times \ell}$ in part (a)).

**Note.** Asks for a proof of Theorem 13.14. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1086-1097; manuscript p. 438.
