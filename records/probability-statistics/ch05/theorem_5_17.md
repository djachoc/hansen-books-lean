[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.17

**Depends on:** Definition 5.5

**Regime.** Conditional normal Y given X has mean X and constant covariance, and X is marginally normal. No additional moment condition is stated.

**Delivers.** Joint normal law and reverse conditional law of X given Y.

**Statement.**
**Theorem 5.17** If

$$
    Y \mid X \sim \mathrm{\nobreakspace N}\left(X, \Sigma _ {Y Y}\right)
$$

and

$$
    X \sim \mathrm{\nobreakspace N}\left(\mu, \Sigma _ {X X}\right)
$$

then

$$
    \binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu}{\mu},\left(\begin{array}{cc}
    \Sigma _ {Y Y}+\Sigma _ {X X} & \Sigma _ {X X} \cr
    \Sigma _ {X X} & \Sigma _ {X X}
    \end{array}\right)\right)
$$

and

$$
    X \mid Y \sim \mathrm{\nobreakspace N}\left(\Sigma _ {Y Y}\left(\Sigma _ {Y Y}+\Sigma _ {X X}\right)^{-1} \mu+\Sigma _ {X X}\left(\Sigma _ {Y Y}+\Sigma _ {X X}\right)^{-1} Y, \Sigma _ {X X}-\Sigma _ {X X}\left(\Sigma _ {Y Y}+\Sigma _ {X X}\right)^{-1} \Sigma _ {X X}\right) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof and hypotheses): Assume $X, Y, \mu \in ℝ^{d}$ ($d \ge 1$) and $\Sigma _ {YY}, \Sigma _ {XX} \in ℝ^{d \times d}$ are symmetric positive semidefinite ($\Sigma _ {YY} \ge 0$, $\Sigma _ {XX} \ge 0$), with $\Sigma _ {YY} + \Sigma _ {XX} \gt 0$ (invertible, e.g., whenever $\Sigma _ {YY} \gt 0$ or $\Sigma _ {XX} \gt 0$ by Horn and Johnson (2012, Corollary 7.1.7)) required for $(\Sigma _ {YY} + \Sigma _ {XX})^{-1}$ in $X \mid Y$; note also the overload of notation whereby $\Sigma _ {YY}$ here denotes the conditional covariance $\mathop{\mathrm{var}}\nolimits[Y \mid X]$ rather than the marginal covariance $\mathop{\mathrm{var}}\nolimits[Y] = \Sigma _ {YY} + \Sigma _ {XX}$. (1) *Joint distribution*: For any $(t, s) \in ℝ^{d} \times ℝ^{d}$, conditioning on $X$ via the law of iterated expectations (`Theorem 4.13`; Bass (2024, Proposition 21.17); Bass (2024, Proposition 21.20)) and applying `Theorem 5.14` first to $Y \mid X \sim \mathrm{N}(X, \Sigma _ {YY})$ and then to $X \sim \mathrm{N}(\mu, \Sigma _ {XX})$ at $t + s$ gives $𝔼[\exp(t'Y + s'X)]$ ${} = 𝔼[\exp(s'X)𝔼[\exp(t'Y) \mid X]]$ ${} = \exp\bigl(\frac{1}{2}t'\Sigma _ {YY}t\bigr)𝔼[\exp((t + s)'X)]$ ${} = \exp\bigl(t'\mu + s'\mu + \frac{1}{2}[t'(\Sigma _ {YY} + \Sigma _ {XX})t + 2t'\Sigma _ {XX}s + s'\Sigma _ {XX}s]\bigr)$, matching the MGF (`Theorem 5.14`) of the stated joint normal law on $ℝ^{2d}$ (`Result (2.23 MGF characterizes the distribution)`; equivalently, $Y = X + \varepsilon$ with $\varepsilon \sim \mathrm{N}(0, \Sigma _ {YY})$ independent of $X$, and $(Y', X')'$ is linear in $(X', \varepsilon')'$ by `Theorem 5.15`). (2) *Reverse conditional distribution*: Assuming $\Sigma _ {YY} + \Sigma _ {XX} \gt 0$, applying `Theorem 5.16` (Lütkepohl (2005, Proposition B.1)) to $(Y, X)$—conditioning $X$ on $Y$, which requires only invertibility of $\mathop{\mathrm{var}}\nolimits[Y] = \Sigma _ {YY} + \Sigma _ {XX}$—gives $X \mid Y \sim \mathrm{N}\bigl(\mu + \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}(Y - \mu),\thinspace \Sigma _ {XX} - \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\Sigma _ {XX}\bigr)$, and rewriting $(𝑰 _ {d} - \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1})\mu = [(\Sigma _ {YY} + \Sigma _ {XX}) - \Sigma _ {XX}] (\Sigma _ {YY} + \Sigma _ {XX})^{-1}\mu = \Sigma _ {YY}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\mu$ yields the stated posterior mean (when $\Sigma _ {XX} \gt 0$ and $\Sigma _ {YY} \gt 0$, `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)` also writes the posterior covariance and mean in precision form as $(\Sigma _ {XX}^{-1} + \Sigma _ {YY}^{-1})^{-1}$ and $(\Sigma _ {XX}^{-1} + \Sigma _ {YY}^{-1})^{-1}(\Sigma _ {XX}^{-1}\mu + \Sigma _ {YY}^{-1}Y)$; if $\Sigma _ {YY} + \Sigma _ {XX} \ge 0$ is singular, replacing $(\Sigma _ {YY} + \Sigma _ {XX})^{-1}$ by $(\Sigma _ {YY} + \Sigma _ {XX})^{+}$ holds almost surely by `Theorem 5.16`).

**Note.** Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 272-297; manuscript p. 118-119.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L774-L862)
