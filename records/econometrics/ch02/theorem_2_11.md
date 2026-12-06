[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.11

**Depends on:** Definition (2.29 linear random coefficient model), Definition 2.1, Theorem 2.3

**Regime.** Random coefficient independent of the regressor vector, both with finite second moments.

**Delivers.** Linear conditional mean and quadratic conditional variance in the regressor vector.

**Statement.**
**Theorem 2.11** In the linear random coefficient model $Y=X^{\prime} \eta$ with $\eta$ independent of $X, 𝔼\Vert X\Vert^{2}\lt\infty$, and $𝔼\Vert\eta\Vert^{2}\lt\infty$, then

$$
    \begin{aligned}
    𝔼[Y \mid X] & =X^{\prime} \beta \cr
    \mathop{\mathrm{var}}\nolimits[Y \mid X] & =X^{\prime} \Sigma X
    \end{aligned}
$$

where $\beta=𝔼[\eta]$ and $\Sigma=\mathop{\mathrm{var}}\nolimits[\eta]$.

**Proof.**
It is interesting, however, to discover that the linear random coefficient model implies a linear CEF. To see this, let $\beta=𝔼[\eta]$ and $\Sigma=\mathop{\mathrm{var}}\nolimits[\eta]$ denote the mean and covariance matrix of $\eta$ and then decompose the random coefficient as $\eta=\beta+u$ where $u$ is distributed independently of $X$ with mean zero and covariance matrix $\Sigma$. Then we can write

$$
    𝔼[Y \mid X]=X^{\prime} 𝔼[\eta \mid X]=X^{\prime} 𝔼[\eta]=X^{\prime} \beta
$$

so the CEF is linear in $X$, and the coefficient $\beta$ equals the expectation of the random coefficient $\eta$.

We can thus write the equation as a linear CEF $Y=X^{\prime} \beta+e$ where $e=X^{\prime} u$ and $u=\eta-\beta$. The error is conditionally mean zero: $𝔼[e \mid X]=0$. Furthermore

$$
    \mathop{\mathrm{var}}\nolimits[e \mid X]=X^{\prime} \mathop{\mathrm{var}}\nolimits[\eta] X=X^{\prime} \Sigma X
$$

so the error is conditionally heteroskedastic with its variance a quadratic function of $X$.

**Note (addendum).** Mathematical completion (proving $Y \in L^{2}(ℙ)$ via independence and measure-theoretic verification): Both conclusions hold $ℙ$-almost surely. Three measure-theoretic steps complete the printed derivation without densities: (1) $L^{2}$*-integrability of* $Y = X^{\prime}\eta$: Before forming $𝔼[Y \mid X]$ and $\mathop{\mathrm{var}}\nolimits[Y \mid X]$ (`Definition 2.1`), observe that $\vert Y\vert^{2} = \vert X^{\prime}\eta\vert^{2} \le \Vert X\Vert^{2}\Vert\eta\Vert^{2}$ pointwise by `Result (Schwarz Inequality B.12)`; because $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \eta$, $\Vert X\Vert^{2}$ and $\Vert\eta\Vert^{2}$ are independent nonnegative random variables (`hansen_2022_probabilitystatistics :: Theorem 4.7`), so `hansen_2022_probabilitystatistics :: Theorem 4.5` gives $𝔼[Y^{2}] \le 𝔼[\Vert X\Vert^{2}\Vert\eta\Vert^{2}] = (𝔼\Vert X\Vert^{2})(𝔼\Vert\eta\Vert^{2}) \lt \infty$ and hence $𝔼\vert Y\vert \lt \infty$! (Notice that independence is crucial even for $𝔼[Y^{2}] \lt \infty$: without $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \eta$, $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert\eta\Vert^{2} \lt \infty$ only guarantee $𝔼\vert Y\vert \lt \infty$, as $X = \eta$ with $𝔼[X^{2}] \lt \infty, 𝔼[X^{4}] = \infty$ gives $𝔼[Y^{2}] = \infty$.) (2) *Conditional mean*: For each $j = 1, \ldots, k$, $𝔼\vert\eta _ {j}\vert \le (𝔼\Vert\eta\Vert^{2})^{1/2} \lt \infty$ and $\eta _ {j} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$ imply $𝔼[\eta _ {j} \mid X] = 𝔼[\eta _ {j}] = \beta _ {j}$ $ℙ$-a.s. (`Davidson (1994, Corollary 10.23)`), and $𝔼\vert X _ {j}\eta _ {j}\vert = 𝔼\vert X _ {j}\vert\thinspace 𝔼\vert\eta _ {j}\vert \lt \infty$, so linearity and `Theorem 2.3` give $𝔼[Y \mid X] = \sum _ {j=1}^{k} 𝔼[X _ {j}\eta _ {j} \mid X] = \sum _ {j=1}^{k} X _ {j}𝔼[\eta _ {j} \mid X] = X^{\prime}\beta$ $ℙ$-a.s. (3) *Conditional variance*: Writing $u := \eta - \beta$ ($u {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$, $𝔼[u] = 0$, $𝔼[uu^{\prime}] = \Sigma$) gives $e = Y - X^{\prime}\beta = X^{\prime}u$ and $e^{2} = \sum _ {i=1}^{k}\sum _ {j=1}^{k} X _ {i}X _ {j}u _ {i}u _ {j}$; for each pair $(i, j)$, $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} u$ implies $𝔼\vert X _ {i}X _ {j}u _ {i}u _ {j}\vert = 𝔼\vert X _ {i}X _ {j}\vert\thinspace 𝔼\vert u _ {i}u _ {j}\vert \le (𝔼\Vert X\Vert^{2})(𝔼\Vert u\Vert^{2}) \lt \infty$ and $𝔼[u _ {i}u _ {j} \mid X] = 𝔼[u _ {i}u _ {j}] = \Sigma _ {ij}$ $ℙ$-a.s., so `Theorem 2.3` and finite-sum linearity give $\mathop{\mathrm{var}}\nolimits[Y \mid X] = 𝔼[e^{2} \mid X] = \sum _ {i, j=1}^{k} X _ {i}X _ {j}\Sigma _ {ij} = X^{\prime}\Sigma X \ge 0$ $ℙ$-a.s.

**Note.** The paragraphs immediately before the theorem condition first on the regressor and then compute the variance of the linear CEF error. Section 2.29 Random Coefficient Model. Source passage: Ch_02/Ch_02.md, lines 1635-1644; proof lines 1619-1633; manuscript p. 48.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1764-L1913). Also: [`theorem_2_11_memLp`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1915-L1937)
