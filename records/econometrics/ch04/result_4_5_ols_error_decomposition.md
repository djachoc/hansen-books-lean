[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.5 OLS error decomposition)

**Depends on:** Assumption 4.2

**Regime.** Deterministic substitution in the linear regression equation, with an invertible sample Gram matrix.

**Delivers.** Exact decomposition of the OLS estimate into the coefficient and its estimation error.

**Statement.**
This is a useful linear decomposition of the estimator $\widehat{\beta}$ into the true parameter $\beta$ and the stochastic component $\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆$.

**Proof.**
At the risk of belaboring the derivation, another way to calculate the same result is as follows. Insert $𝒀=𝑿 \beta+𝒆$ into the formula for $\widehat{\beta}$ to obtain

$$
    \begin{aligned}
    \widehat{\beta} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime}(𝑿 \beta+𝒆)\right) \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \beta+\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒆\right) \cr
    & =\beta+\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆 . \qquad (4.6)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Exact deterministic hypothesis: $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, equivalently $𝑿'𝑿 \gt 0$ so $(𝑿'𝑿)^{-1}$ exists (`Definition (A.6 matrix rank nonsingularity and inverse)`). On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, matrix associativity and distributivity (`Definition (A.4 matrix multiplication)`) together with $(𝑿'𝑿)^{-1}(𝑿'𝑿) = 𝑰 _ {k}$ yield $\widehat{\beta} = \beta + (𝑿'𝑿)^{-1}𝑿'𝒆$ pointwise for every $(𝒀, 𝑿)$ satisfying $𝒀 = 𝑿\beta + 𝒆$, needing no randomness or moment condition; if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, $(𝑿'𝑿)^{-1}$ does not exist and replacing it by the Moore–Penrose pseudoinverse $(𝑿'𝑿)^{+}$ gives $\widehat{\beta}^{+} = (𝑿'𝑿)^{+}𝑿'𝑿\beta + (𝑿'𝑿)^{+}𝑿'𝒆$ where $(𝑿'𝑿)^{+}𝑿'𝑿 \ne 𝑰 _ {k}$ annihilates the $\ker(𝑿)$ component of $\beta$.

**Note.** The preceding display substitutes the regression equation into the matrix formula for OLS. Section 4.5 Expectation of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 190-190; proof lines 180-188; manuscript p. 101.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L400-L407)
