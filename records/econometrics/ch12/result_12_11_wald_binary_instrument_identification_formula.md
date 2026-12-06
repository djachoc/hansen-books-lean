[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.11 Wald binary-instrument identification formula)

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation), Definition 12.1

**Regime.** bivariate structural model Y = X beta + alpha + e with binary instrument Z in {0, 1}, E[e &#124; Z] = 0, and E[X &#124; Z = 1] != E[X &#124; Z = 0]

**Delivers.** closed-form ratio-of-conditional-mean-differences representation (12.27) for the structural slope beta

**Statement.**
In many cases including the Card proximity example the excluded instrument is a binary (dummy) variable. Let's focus on that case and suppose that the model has just one endogenous regressor and no other regressors beyond the intercept. The model can be written as $Y=X \beta+\alpha+e$ with $𝔼[e \mid Z]=0$ and $Z$ binary.

$$
    \beta=\frac{𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0]}{𝔼[X \mid Z=1]-𝔼[X \mid Z=0]} . \qquad (12.27)
$$

**Proof.**
Take expectations of the structural equation given $Z=1$ and $Z=0$, respectively. We obtain

$$
    \begin{aligned}
    & 𝔼[Y \mid Z=1]=𝔼[X \mid Z=1] \beta+\alpha \cr
    & 𝔼[Y \mid Z=0]=𝔼[X \mid Z=0] \beta+\alpha .
    \end{aligned}
$$

Subtracting and dividing we obtain an expression for the slope coefficient

**Note (addendum).** Mathematical completion: Exact measure-theoretic hypotheses for (12.27) are $𝔼\vert Y\vert \lt \infty$, $𝔼\vert X\vert \lt \infty$, $Z \in \lbrace0, 1\rbrace$ $ℙ$-a.s. with non-degenerate instrument probability $p := ℙ(Z = 1) \in (0, 1)$ (so both conditioning events $\lbrace Z = 1\rbrace$ and $\lbrace Z = 0\rbrace$ have strictly positive measure and elementary conditional expectations $𝔼[W \mid Z = z] = 𝔼[W\mathbb{1}\lbrace Z = z\rbrace]/ℙ(Z = z)$ are uniquely defined real numbers, `hansen_2022_probabilitystatistics :: Definition 4.14`), conditional mean independence $𝔼[e \mid Z = 1] = 𝔼[e \mid Z = 0]$ (implied by $𝔼[e \mid Z] = 0$ $ℙ$-a.s.), and relevance $𝔼[X \mid Z = 1] \neq 𝔼[X \mid Z = 0]$. Notably, for a binary instrument $Z \in \lbrace0, 1\rbrace$ with $p \in (0, 1)$, weak uncorrelatedness $\mathop{\mathrm{Cov}}\nolimits(Z, e) = 0$ (i.e., $𝔼[Z e] = p𝔼[e]$) is *algebraically equivalent* to $𝔼[e \mid Z = 1] = 𝔼[e \mid Z = 0]$: indeed, $\mathop{\mathrm{Cov}}\nolimits(Z, e) = 𝔼[Ze] - p\big(p𝔼[e \mid Z = 1] + (1 - p)𝔼[e \mid Z = 0]\big) = p(1 - p)\big(𝔼[e \mid Z = 1] - 𝔼[e \mid Z = 0]\big)$! Applying the same identity to $Y$ and $X$ shows $\mathop{\mathrm{Cov}}\nolimits(Z, Y) = p(1 - p)(𝔼[Y \mid Z = 1] - 𝔼[Y \mid Z = 0])$ and $\mathop{\mathrm{Cov}}\nolimits(Z, X) = p(1 - p)(𝔼[X \mid Z = 1] - 𝔼[X \mid Z = 0])$, so under finite second moments the Wald ratio (12.27) coincides with the population IV ratio $\mathop{\mathrm{Cov}}\nolimits(Z, Y)/\mathop{\mathrm{Cov}}\nolimits(Z, X)$. If $𝔼[X \mid Z = 1] = 𝔼[X \mid Z = 0]$, the denominator vanishes and $\beta$ is completely unidentified (`Section 12.35`).

**Note.** Obtained by differencing the conditional expectations given $Z = 1$ and $Z = 0$ immediately above (12.27). Section 12.11 Wald Estimator. Source passage: Ch_12/Ch_12.md, lines 571-571, 584-586; proof lines 573-582; manuscript p. 343-344.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L878-L991)
