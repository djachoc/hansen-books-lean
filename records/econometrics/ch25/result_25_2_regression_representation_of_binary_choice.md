[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.2 regression representation of binary choice)

**Depends on:** Definition (25.2 response probability)

**Regime.** random pair (Y, X) with binary outcome Y in {0, 1} and X in R^k

**Delivers.** regression decomposition Y = P(X) + e with E[e &#124; X] = 0, two-point conditional distribution of e, and conditional variance var[e &#124; X] = P(X)(1 - P(X))

**Statement.**
The variables satisfy the regression framework

$$
    \begin{aligned}
    Y & =P(X)+e \cr
    𝔼[e \mid X] & =0 .
    \end{aligned}
$$

The error $e$ is not "classical". It has the two-point conditional distribution

$$
    e=\left\lbrace\begin{array}{cc}
    1-P(X), & \text { with probability } P(X) \cr
    -P(X), & \text { with probability } 1-P(X) .
    \end{array}\right. \qquad (25.1)
$$

It is also highly heteroskedastic with conditional variance

$$
    \mathop{\mathrm{var}}\nolimits[e \mid X]=P(X)(1-P(X)) . \qquad (25.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (25.1) and (25.2)): Let $Y \in \lbrace0, 1\rbrace$ a.s. and $P(X) := 𝔼[Y \mid X] \in [0, 1]$ a.s. (`Integrable Y` holds since $\vert Y\vert \le 1$). Defining $e := Y - P(X)$ gives $Y = P(X) + e$, and $\sigma(X)$-measurability of $P(X)$ with linearity of conditional expectation (`Theorem 2.3`) yields $𝔼[e \mid X] = 𝔼[Y \mid X] - P(X) = 0$ a.s. Because $\lbrace Y = 1\rbrace$ and $\lbrace Y = 0\rbrace$ partition $\Omega$ up to a $ℙ$-null set, $e = 1 - P(X)$ on $\lbrace Y = 1\rbrace$ (conditional probability $ℙ[Y = 1 \mid X] = 𝔼[Y \mid X] = P(X)$ a.s.) and $e = -P(X)$ on $\lbrace Y = 0\rbrace$ (conditional probability $ℙ[Y = 0 \mid X] = 1 - P(X)$ a.s.), establishing (25.1) (degenerating to a point mass at ${0}$ where $P(X) \in \lbrace0, 1\rbrace$). Since $\vert e\vert \le 1$ implies $e^{2} \in L^{1}(ℙ)$, summing over (25.1) (or using $Y^{2} = Y$ a.s.) gives $\mathop{\mathrm{var}}\nolimits[e \mid X]$ ${} = 𝔼[e^{2} \mid X] - (𝔼[e \mid X])^{2}$ ${} = (1 - P(X))^{2}P(X) + (-P(X))^{2}(1 - P(X))$ ${} = P(X)(1 - P(X))[(1 - P(X)) + P(X)]$ ${} = P(X)(1 - P(X))$ a.s. (`hansen_2022_probabilitystatistics :: Result (3.2 Bernoulli moments)`), establishing (25.2). Note that $\mathop{\mathrm{var}}\nolimits[e \mid X] \in [0, 1/4]$ is non-constant unless $P(X) \in \lbrace p _ {0}, 1 - p _ {0}\rbrace$ a.s. for a constant $p _ {0} \in [0, 1]$, and $e$ is never independent of $X$ unless $P(X)$ is constant a.s. because the conditional support $\lbrace1 - P(X), -P(X)\rbrace$ shifts with $P(X)$.

**Note.** Verification of (25.1) and (25.2) is posed in Exercise 25.3 (marked UNVERIFIED). Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 39-61; manuscript p. 812.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L686-L723)
