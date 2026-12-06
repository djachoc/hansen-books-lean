[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.10 selected sample CEF in Heckman model)

**Depends on:** Definition (27.3 inverse Mills ratio), Result (27.9 sample selection CEF under normal selection error), Definition (27.10 Heckman sample selection model)

**Regime.** Heckman sample selection model with Y* = X'beta + e, S = 1{Z'gamma + u > 0}, Y = Y* if S = 1, and (e, u) jointly normal N(0, [[sigma^2, sigma_21], [sigma_21, 1]]) conditional on (X, Z)

**Delivers.** selected-sample conditional expectation E[Y &#124; X, Z, S = 1] = X'beta + sigma_21 lambda(Z'gamma)

**Statement.**
Based on the same calculations as discussed in the previous section, the CEF of $Y$ in the selected sample is

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+\sigma _ {21} \lambda\left(Z^{\prime} \gamma\right) \qquad (27.7)
$$

where $\lambda(x)$ is the inverse Mills ratio.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (27.7) and selected-sample conditional variance): Assume

$$
    (e, u)' \mid (X, Z) \sim \mathrm{N}\bigl(0, \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix}\bigr)
$$

with $\sigma^{2} \ge \sigma _ {21}^{2}$ (so $\sigma _ {21} = \rho\sigma$ with $\rho \in [-1, 1]$ when ${\sigma \gt 0}$). Conditional on $(X, Z) = (x, z)$, $u \sim \mathrm{N}(0, 1)$, so $\lbrace S = 1\rbrace = \lbrace u \gt -z'\gamma\rbrace$ has strictly positive probability $ℙ[S = 1 \mid X = x, Z = z] = 1 - \Phi(-z'\gamma) = \Phi(z'\gamma) \gt 0$. Applying `hansen_2022_probabilitystatistics :: Theorem 5.16` (with $\Sigma _ {uu} = 1 \gt 0$) and `hansen_2022_probabilitystatistics :: Theorem 5.13` to $(e, u)'$ conditional on $(X, Z)$ yields the orthogonal decomposition $e = \sigma _ {21}u + \varepsilon$ where $\varepsilon := e - \sigma _ {21}u \sim \mathrm{N}(0, \sigma^{2} - \sigma _ {21}^{2})$ satisfies $\mathop{\mathrm{cov}}\nolimits(\varepsilon, u) = \sigma _ {21} - \sigma _ {21} = 0$ and hence $\varepsilon \perp u$ conditional on $(X, Z)$ (including the boundary case $\sigma^{2} = \sigma _ {21}^{2}$ where $\varepsilon = 0$ a.s.). Since $Y = X'\beta + \sigma _ {21}u + \varepsilon$ on $\lbrace S = 1\rbrace$ and $(e, u) \perp (X, Z)$, Fubini's theorem gives $𝔼[\varepsilon \mid X = x, Z = z, u \gt -z'\gamma] = 𝔼[\varepsilon] = 0$, while integrating $\phi'(t) = -t\phi(t)$ gives $𝔼[u \mid u \gt -z'\gamma] = \frac{\int _ {-z'\gamma}^{\infty}t\phi(t)\thinspace dt}{\Phi(z'\gamma)} = \frac{\phi(-z'\gamma)}{\Phi(z'\gamma)} = \lambda(z'\gamma)$ (`hansen_2022_probabilitystatistics :: Theorem 5.8`), proving $𝔼[Y \mid X = x, Z = z, S = 1] = x'\beta + \sigma _ {21}\lambda(z'\gamma) = x'\beta + \rho\sigma\lambda(z'\gamma)$ (Heckman (1979)). Moreover, because $\varepsilon \perp u$ and $\mathop{\mathrm{var}}\nolimits[u \mid u \gt -z'\gamma] = 1 - (z'\gamma)\lambda(z'\gamma) - \lambda(z'\gamma)^{2} = 1 + \lambda'(z'\gamma)$ (`hansen_2022_probabilitystatistics :: Theorem 5.8`), the selected-sample error $\eta := Y - X'\beta - \sigma _ {21}\lambda(Z'\gamma)$ has $𝔼[\eta \mid X, Z, S = 1] = 0$ and conditional variance $\mathop{\mathrm{var}}\nolimits[\eta \mid X, Z, S = 1] = (\sigma^{2} - \sigma _ {21}^{2}) + \sigma _ {21}^{2}(1 + \lambda'(Z'\gamma)) = \sigma^{2} + \sigma _ {21}^{2}\lambda'(Z'\gamma) = \sigma^{2}\bigl[1 - \rho^{2}\lambda(Z'\gamma)(Z'\gamma + \lambda(Z'\gamma))\bigr]$, which is inherently heteroskedastic whenever $\sigma _ {21} \ne 0$ and $Z'\gamma$ varies.

**Note.** The text states that (27.7) follows from the same calculation as (27.6) in Result (27.9 sample selection CEF under normal selection error); Exercise 27.8 also asks the reader to show (27.7). Section 27.10 Heckman's Model. Source passage: Ch_27/Ch_27.md, lines 413-419; manuscript p. 864.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Heckman, James (1979): “Sample selection bias as a specification error,” *Econometrica*, 47, 153-161. · [DOI 10.2307/1912352](https://doi.org/10.2307/1912352)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L436-L465)
