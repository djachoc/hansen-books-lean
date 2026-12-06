[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.4 scale non-identification and identified parameters)

**Depends on:** Definition (25.2 marginal effect), Definition (25.3 binary choice index model), Definition (25.4 latent variable binary choice model), Result (25.4 equivalence of latent variable and index models)

**Regime.** latent variable model Y* = X'beta + e with Y = 1{Y* > 0} and e = sigma * varepsilon where varepsilon ~ G(u) has unit variance

**Delivers.** separate non-identification of (beta, sigma) and point identification of scaled coefficients beta* = beta/sigma, coefficient ratios, and marginal effects

**Statement.**
You may have noticed that we have discussed cases where the error $e$ is either standard normal or standard logistic, that is, their scale is fixed. This is because the scale of the error distribution is not identified.

While the coefficient $\beta$ is not identified the following parameters are identified:

1. Scaled coefficients: $\beta^{\ast}=\beta / \sigma$.
2. Ratios of coefficients: $\beta _ {1} / \beta _ {2}=\beta _ {1}^{\ast} / \beta _ {2}^{\ast}$.
3. Marginal effects: $\frac{\partial}{\partial x} P(x)=\frac{\beta}{\sigma} g\left(\frac{x^{\prime} \beta}{\sigma}\right)=\beta^{\ast} g\left(x^{\prime} \beta^{\ast}\right)$.

These only depend on $\beta^{\ast}$ so are identified.

**Proof.**
To see this, suppose that $e=\sigma \varepsilon$ where $\varepsilon$ has a distribution $G(u)$ with unit variance. Then the response probability is

$$
    ℙ[Y=1 \mid X=x]=ℙ\left[\sigma e\gt-x^{\prime} \beta\right]=G\left(\frac{x^{\prime} \beta}{\sigma}\right)=G\left(x^{\prime} \beta^{\ast}\right)
$$

where $\beta^{\ast}=\beta / \sigma$. This is an index model with coefficient $\beta^{\ast}$. This means that $\beta$ and $\sigma$ are not separately identified; only the ratio $\beta^{\ast}=\beta / \sigma$ is identified. The standard solution is to normalize $\sigma$ to a convenient value. The probit and logit models use the normalizations $\sigma=1$ and $\sigma=\pi / \sqrt{3} \simeq 1.8$, respectively.

Two consequences of the above analysis are that (1) interpretation of the coefficient vector $\beta$ cannot be separated from the scale of the error; and (2) the coefficients of probit and logit models cannot be compared without rescaling. In general, it is best to interpret the coefficient of a probit model as $\beta / \sigma$, the structural coefficient scaled by the stuctural standard deviation, and to interpret the coefficient of a logit model as $\beta / v$, the structural coefficient scaled by the structural logistic scale parameter $v=\sigma \sqrt{3} / \pi$. For a rough comparison ${ }^{2}$ of probit and logit coefficients multiply the probit coefficients by 1.8 or divide the logit coefficients by 1.8.

**Note (printed slip).** In the response probability display of the derivation, the middle expression prints $ℙ[\sigma e \gt -x'\beta]$; read $ℙ[\sigma \varepsilon \gt -x'\beta]$ since $e = \sigma \varepsilon$.

**Note (addendum).** Mathematical completion: Separate non-identification of $(\beta, \sigma)$ holds for ${\sigma \gt 0}$ ($\varepsilon \perp X$ with continuous symmetric CDF $G$): for every $c \gt 0$, replacing $(\beta, \sigma)$ by $(c\beta, c\sigma)$ leaves $\beta^{\ast} = \beta/\sigma$ and hence $P(x) = G(x^{\prime}\beta^{\ast})$ and the joint law of $(Y, X)$ unchanged (and when $X$ includes a constant intercept $X _ {1} \equiv 1$, location shifts $e \mapsto e + \mu$ are likewise absorbed into $\beta _ {1} \mapsto \beta _ {1} + \mu$, necessitating a zero-location normalization $𝔼[\varepsilon] = 0$ or $\mathop{\mathrm{med}}\nolimits[\varepsilon] = 0$; in the logit model, normalizing the standard logistic scale $v = 1$ sets $\mathop{\mathrm{var}}\nolimits[e] = \pi^{2}/3$, i.e., $\sigma = \pi/\sqrt{3} \approx 1.8138$ by `hansen_2022_probabilitystatistics :: Result (3.15 logistic moments)`). Conversely, point identification of $\beta^{\ast}$ in item 1 requires two omitted premises: (a) strict monotonicity of $G$ on $ℝ$ (so $G^{-1} : (0, 1) \to ℝ$ exists; if $G$ is flat outside $[-1, 1]$ and $\vert X^{\prime}\beta^{\ast}\vert \gt 1$ a.s., local perturbations of $\beta^{\ast}$ leave $P(X) \in \lbrace0, 1\rbrace$ unchanged) and (b) regressor non-collinearity $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \in ℝ^{k} \setminus \lbrace0\rbrace$ (e.g. $𝔼[XX^{\prime}] \gt 0$), under which $G(X^{\prime}\beta _ {1}^{\ast}) = G(X^{\prime}\beta _ {2}^{\ast})$ a.s. implies $X^{\prime}(\beta _ {1}^{\ast} - \beta _ {2}^{\ast}) = 0$ a.s. and hence $\beta _ {1}^{\ast} = \beta _ {2}^{\ast}$. In item 2, identification of $\beta _ {1}/\beta _ {2} = \beta _ {1}^{\ast}/\beta _ {2}^{\ast}$ additionally requires $\beta _ {2} \ne 0$ (equivalently $\beta _ {2}^{\ast} \ne 0$), and item 3 requires differentiability $g = G^{\prime}$ and functionally independent continuous coordinates of $x$.

**Note.** The scale-invariance argument sits between the opening non-identification claim and the numbered list of identified parameters. Footnote 2 notes that rescaling probit or logit coefficients by 1.8 gives only a rough comparison because the normalization aligns the error scale while the two models remain different. Section 25.4 Latent Variable Interpretation. Source passage: Ch_25/Ch_25.md, lines 139-139, 150-156; proof lines 140-148; manuscript p. 815.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L822-L850)
