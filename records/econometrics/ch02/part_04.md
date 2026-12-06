[Econometrics: records](../README.md) / [`ch02`](../ch02.md) / part 4 of 4

### Definition (2.25 best linear approximation)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
We start by defining the mean-square approximation error of $X^{\prime} \beta$ to $m(X)$ as the expected squared difference between $X^{\prime} \beta$ and the conditional expectation $m(X)$

$$
    d(\beta)=𝔼\left[\left(m(X)-X^{\prime} \beta\right)^{2}\right] .
$$

The function $d(\beta)$ is a measure of the deviation of $X^{\prime} \beta$ from $m(X)$. If the two functions are identical then $d(\beta)=0$, otherwise $d(\beta)\gt0$. We can also view the mean-square difference $d(\beta)$ as a density-weighted average of the function $\left(m(X)-X^{\prime} \beta\right)^{2}$ since

$$
    d(\beta)=\int _ {ℝ^{k}}\left(m(x)-x^{\prime} \beta\right)^{2} f _ {X}(x) d x
$$

where $f _ {X}(x)$ is the marginal density of $X$.

We can then define the best linear approximation to the conditional $m(X)$ as the function $X^{\prime} \beta$ obtained by selecting $\beta$ to minimize $d(\beta)$ :

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} d(b) . \qquad (2.46)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 2.1` parts 1–2, `Result (Conditional Expectation Inequality B.29)` gives $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$ and $𝔼[(X^{\prime}b)^{2}] = b^{\prime}𝑸 _ {XX}b \lt \infty$, so $d(b) = 𝔼[(m(X) - X^{\prime}b)^{2}] \in [0, \infty)$ is finite for every $b \in ℝ^{k}$. Note two measure-theoretic refinements: (1) $\text{"}d(\beta) = 0$ if the two functions are identical, otherwise $d(\beta) \gt 0$" holds modulo $ℙ _ {X}$-null sets, i.e., $d(\beta) = 0 \iff m(X) = X^{\prime}\beta$ $ℙ$-almost surely (`hansen_2022_probabilitystatistics :: Result (2.16 variance and degeneracy)`); and (2) for arbitrary regressor distributions $ℙ _ {X}$ (discrete, continuous, or mixed), $d(\beta) = \int _ {ℝ^{k}} (m(x) - x^{\prime}\beta)^{2}\thinspace dℙ _ {X}(x)$, which specializes to $\int _ {ℝ^{k}} (m(x) - x^{\prime}\beta)^{2}f _ {X}(x)\thinspace dx$ when $X$ has a Lebesgue density $f _ {X}$.

**Note.** Section 2.25 Best Linear Approximation. Source passage: Ch_02/Ch_02.md, lines 1480-1498; manuscript p. 44.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (2.25 equivalence of linear approximation and prediction)

**Depends on:** Definition (2.25 best linear approximation), Definition 2.5, Theorem 2.9, Theorem 2.3, Exercise 2.19

**Regime.** Population linear projection and conditional mean, inherited: Assumption 2.1.

**Delivers.** Equality of the coefficients minimizing squared approximation error and squared prediction error.

**Statement.**
Despite the different definitions, it turns out that the best linear predictor and the best linear approximation are identical.

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b) \qquad (2.18)
$$

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} d(b) . \qquad (2.46)
$$

**Proof.**
By the same steps as in (2.18) plus an application of conditional expectations we can find that

$$
    \begin{aligned}
    \beta & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X m(X)]  \qquad (2.47)
    \end{aligned}
$$

$$
    \begin{aligned}
    & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \qquad (2.48)
    \end{aligned}
$$

(see Exercise 2.19). Thus (2.46) equals (2.18). We conclude that the definition (2.46) can be viewed as an alternative motivation for the linear projection coefficient.

**Note (addendum).** Mathematical completion (self-contained proof of (2.47)–(2.48) without relying on `Exercise 2.19`): Because `Exercise 2.19` is an unsolved exercise (`UNVERIFIED`), supply a complete proof under `Assumption 2.1` via two independent routes: (1) *Direct* $L^{2}$*-orthogonal decomposition*: Let $e _ {\mathrm{CEF}} := Y - m(X)$ be the CEF error. By `Theorem 2.5` and `Result (Conditional Expectation Inequality B.29)`, $e _ {\mathrm{CEF}} \in L^{2}(ℙ)$ and $m(X) - X^{\prime}b \in L^{2}(ℙ)$ for every $b \in ℝ^{k}$; hence `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\vert e _ {\mathrm{CEF}}(m(X) - X^{\prime}b)\vert \le (𝔼[e _ {\mathrm{CEF}}^{2}])^{1/2}(d(b))^{1/2} \lt \infty$, and `Theorem 2.4` part 4 yields $𝔼[e _ {\mathrm{CEF}}(m(X) - X^{\prime}b)] = 0$. Expanding $Y - X^{\prime}b = e _ {\mathrm{CEF}} + (m(X) - X^{\prime}b)$ therefore gives $S(b) = 𝔼[e _ {\mathrm{CEF}}^{2}] + d(b)$ for *every* $b \in ℝ^{k}$! Since $𝔼[e _ {\mathrm{CEF}}^{2}]$ is independent of $b$, $S(b)$ and $d(b)$ differ by an additive constant and share the exact same minimizer(s) on $ℝ^{k}$ (even if $𝑸 _ {X X}$ is singular!). (2) *Explicit normal-equation derivation of (2.47)–(2.48)*: Expanding $d(b) = 𝔼[m(X)^{2}] - 2b^{\prime}𝔼[Xm(X)] + b^{\prime}𝑸 _ {XX}b$ (where $\Vert 𝔼[Xm(X)]\Vert \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[m(X)^{2}])^{1/2} \lt \infty$) and applying `Result (2.18 minimization of a quadratic function)` with symmetric $𝑸 _ {XX} \gt 0$ yields the unique minimizer $\beta^{\ast} = (𝔼[XX^{\prime}])^{-1}𝔼[Xm(X)]$ (2.47). For each coordinate $j \in \lbrace1, \ldots, k\rbrace$, `Assumption 2.1` and `Result (Cauchy-Schwarz Inequality B.32)` give $𝔼\vert Y\vert \lt \infty$ and $𝔼\vert X _ {j}Y\vert \le (𝔼[X _ {j}^{2}])^{1/2}(𝔼[Y^{2}])^{1/2} \lt \infty$, so the Conditioning Theorem (`Theorem 2.3`) gives $𝔼[X _ {j}m(X)] = 𝔼[X _ {j}𝔼[Y \mid X]] = 𝔼[X _ {j}Y]$, proving $𝔼[X m(X)] = 𝔼[X Y]$ and $\beta^{\ast} = (𝔼[XX^{\prime}])^{-1}𝔼[XY] = \beta$ (2.48).

**Note.** The paragraph and equations (2.47) and (2.48) give the argument in outline and refer the calculation to Exercise 2.19. Exercise 2.19 is UNVERIFIED. It asks the reader to derive the two moment formulas and their equality. Section 2.25 Best Linear Approximation. Source passage: Ch_02/Ch_02.md, lines 1502-1502; proof lines 1503-1517; manuscript p. 44.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1317-L1418). Also: [`result_2_25_equivalence_linear_approximation_prediction_memLp`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1420-L1524)

---

### Definition (2.26 regression to the mean)

**Depends on:** none

**Statement.**
The term **regression** originated in an influential paper by Francis Galton (1886) where he examined the joint distribution of the stature (height) of parents and children. Effectively, he was estimating the conditional expectation of children's height given their parent's height. Galton discovered that this conditional expectation was approximately linear with a slope of 2/3. This implies that *on average* a child's height is more mediocre (average) than his or her parent's height. Galton called this phenomenon **regression to the mean**, and the label **regression** has stuck to this day to describe most conditional relationships.

**Note.** Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1521-1521; manuscript p. 45.

**Note (references).** (1) Galton, Francis (1886): “Regression Towards Mediocrity in Hereditary Stature,” *The Journal of the Anthropological Institute of Great Britain and Ireland*, 15, 246-263. · [DOI 10.2307/2841583](https://doi.org/10.2307/2841583)

---

### Result (2.26 regression slope in a stable population)

**Depends on:** Theorem 2.10, Result (Cauchy-Schwarz Inequality B.32)

**Regime.** Simple population projection with common means, equal positive finite variances, and degeneracy excluded as in the text.

**Delivers.** The slope is the correlation and is strictly less than one in the stated nondegenerate case.

**Statement.**
One of Galton's fundamental insights was to recognize that if the marginal distributions of $Y$ and $X$ are the same (e.g. the heights of children and parents in a stable environment) then the regression slope in a linear projection is always less than one.

**Referenced equations:**

$$
    \alpha=\mu _ {Y}-\mu _ {X}^{\prime} \beta \qquad (2.39)
$$

$$
    \beta=\mathop{\mathrm{var}}\nolimits[X]^{-1} \mathop{\mathrm{cov}}\nolimits(X, Y) . \qquad (2.40)
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.**
To be more precise, take the simple linear projection

$$
    Y=X \beta+\alpha+e \qquad (2.49)
$$

where $Y$ equals the height of the child and $X$ equals the height of the parent. Assume that $Y$ and $X$ have the same expectation so that $\mu _ {Y}=\mu _ {X}=\mu$. Then from (2.39) $\alpha=(1-\beta) \mu$ so we can write the linear projection (2.49) as

$$
    𝒫(Y \mid X)=(1-\beta) \mu+X \beta .
$$

This shows that the projected height of the child is a weighted average of the population expectation $\mu$ and the parent's height $X$ with weights $\beta$ and $1-\beta$. When the height distribution is stable across generations so that $\mathop{\mathrm{var}}\nolimits[Y]=\mathop{\mathrm{var}}\nolimits[X]$, then this slope is the simple correlation of $Y$ and $X$. Using (2.40)

$$
    \beta=\frac{\mathop{\mathrm{cov}}\nolimits(X, Y)}{\mathop{\mathrm{var}}\nolimits[X]}=\mathop{\mathrm{corr}}\nolimits(X, Y) .
$$

By the Cauchy-Schwarz inequality (B.32), $-1 \leq \mathop{\mathrm{corr}}\nolimits(X, Y) \leq 1$, with $\mathop{\mathrm{corr}}\nolimits(X, Y)=1$ only in the degenerate case $Y=X$. Thus if we exclude degeneracy, $\beta$ is strictly less than 1.

This means that on average, a child's height is more mediocre (closer to the population average) than the parent's.

**Note (printed slip).** The text calls the projected height a weighted average of μ and the parent's height X “with weights β and 1 − β”. In the display for the projection of Y on X, (1 − β)μ + Xβ, the weight on μ is 1 − β and the weight on X is β.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note on the weights $1 - \beta$ and $\beta$, make the moment, non-degeneracy, and equality/shrinkage conditions exact: (1) Forming $\beta = \mathop{\mathrm{cov}}\nolimits(X, Y)/\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{corr}}\nolimits(X, Y)$ (`Theorem 2.10` and `hansen_2022_probabilitystatistics :: Definition 4.13`) requires $0 \lt \mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$. (2) By the equality condition in `Result (Cauchy-Schwarz Inequality B.32)` (`hansen_2022_probabilitystatistics :: Theorem 4.12`), for $0 \lt \mathop{\mathrm{var}}\nolimits[X], \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, $\mathop{\mathrm{corr}}\nolimits(X, Y) = 1 \iff Y - \mu _ {Y} = c(X - \mu _ {X})$ $ℙ$-almost surely for some $c \gt 0$; imposing $\mu _ {Y} = \mu _ {X} = \mu$ and $\mathop{\mathrm{var}}\nolimits[Y] = c^{2}\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{var}}\nolimits[X] \gt 0$ forces $c = 1$, so $\beta = 1$ holds if and only if $Y = X$ $ℙ$*-almost surely* (not merely identically). (3) Excluding $Y = X$ $ℙ$-a.s. yields $\beta \in [-1, 1)$, whereas strict shrinkage $\vert 𝒫(Y \mid X) - \mu\vert = \vert\beta\vert\thinspace\vert X - \mu\vert \lt \vert X - \mu\vert$ toward $\mu$ (on $\lbrace X \ne \mu\rbrace$) additionally requires ${\vert\beta\vert \lt 1}$, excluding the perfect negative-correlation case $\beta = \mathop{\mathrm{corr}}\nolimits(X, Y) = -1$ ($Y = 2\mu - X$ $ℙ$-a.s., where $𝒫(Y \mid X) - \mu = -(X - \mu)$ preserves distance from $\mu$).

**Note.** Section 2.26 evaluates the intercept and slope and bounds the correlation using Cauchy–Schwarz. Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1523-1523; proof lines 1525-1545; manuscript p. 45.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1526-L1571). Also: [`result_2_26_regression_slope_stable_population_ge_neg_one`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1573-L1584)

---

### Definition (2.26 regression fallacy)

**Depends on:** Definition (2.26 regression to the mean)

**Statement.**
A common error – known as the **regression fallacy** – is to infer from ${\beta\lt1}$ that the population is **converging**, meaning that its variance is declining towards zero. This is a fallacy because we derived the implication ${\beta\lt1}$ under the assumption of constant means and variances. So certainly ${\beta\lt1}$ does not imply that the variance $Y$ is less than than the variance of $X$.

**Note.** Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1547-1547; manuscript p. 45.

---

### Result (2.26 condition for variance convergence)

**Depends on:** Definition (2.18 linear projection model), Theorem 2.9

**Regime.** Simple population projection with positive regressor variance and finite second moments.

**Delivers.** Necessary and sufficient condition for outcome variance to be below regressor variance.

**Statement.**
Then $\mathop{\mathrm{var}}\nolimits[Y]\lt\mathop{\mathrm{var}}\nolimits[X]$ if and only if

$$
    \beta^{2}\lt1-\frac{\mathop{\mathrm{var}}\nolimits[e]}{\mathop{\mathrm{var}}\nolimits[X]}
$$

which is not implied by the simple condition ${\vert\beta\vert\lt1}$.

**Referenced equations:**

$$
    Y=X \beta+\alpha+e \qquad (2.49)
$$

**Proof.**
Another way of seeing this is to examine the conditions for convergence in the context of equation (2.49). Since $X$ and $e$ are uncorrelated, it follows that

$$
    \mathop{\mathrm{var}}\nolimits[Y]=\beta^{2} \mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[e] .
$$

**Note (addendum).** Mathematical completion: Assume $𝔼[Y^{2}] \lt \infty$ and $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$, so `Theorem 2.10` and `Result (2.18 mean-zero projection error with a constant)` give $𝔼[e] = 0$, $\mathop{\mathrm{cov}}\nolimits(X, e) = 0$, and (`hansen_2022_probabilitystatistics :: Theorem 4.10`) $\mathop{\mathrm{var}}\nolimits[Y] = \mathop{\mathrm{var}}\nolimits[X\beta + \alpha] + \mathop{\mathrm{var}}\nolimits[e] = \beta^{2}\mathop{\mathrm{var}}\nolimits[X] + \mathop{\mathrm{var}}\nolimits[e]$; dividing by $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ yields $\mathop{\mathrm{var}}\nolimits[Y] \lt \mathop{\mathrm{var}}\nolimits[X] \iff \beta^{2} \lt 1 - \mathop{\mathrm{var}}\nolimits[e]/\mathop{\mathrm{var}}\nolimits[X]$ (equivalently, when $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$ and $\mathop{\mathrm{cov}}\nolimits(X, Y) \neq 0$, $\beta^{2} \lt \mathop{\mathrm{corr}}\nolimits(X, Y)^{2}$ since $\mathop{\mathrm{var}}\nolimits[e] = (1 - \mathop{\mathrm{corr}}\nolimits(X, Y)^{2})\mathop{\mathrm{var}}\nolimits[Y]$). Explicit counterexample showing ${\vert\beta\vert \lt 1}$ is even compatible with *diverging* variance $\mathop{\mathrm{var}}\nolimits[Y] \gt \mathop{\mathrm{var}}\nolimits[X]$: if $X \sim \mathrm{N}(0, 1)$ and $e \sim \mathrm{N}(0, 3)$ are independent with $Y = \frac{1}{2}X + e$, then $\vert\beta\vert = \frac{1}{2} \lt 1$ yet $\mathop{\mathrm{var}}\nolimits[Y] = \frac{1}{4} + 3 = \frac{13}{4} \gt 1 = \mathop{\mathrm{var}}\nolimits[X]$.

**Note.** The text uses orthogonality of the projection error to decompose the outcome variance. Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1555-1561; proof lines 1549-1553; manuscript p. 45.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1586-L1634)

---

### Definition (2.27 reverse regression)

**Depends on:** Definition 2.5

**Statement.**
Galton noticed another interesting feature of the bivariate distribution. There is nothing special about a regression of $Y$ on $X$. We can also regress $X$ on $Y$. (In his heredity example this is the best linear predictor of the height of parents given the height of their children.) This regression takes the form

$$
    X=Y \beta^{\ast}+\alpha^{\ast}+e^{\ast} . \qquad (2.50)
$$

This is sometimes called the **reverse regression**. In this equation, the coefficients $\alpha^{\ast}, \beta^{\ast}$ and error $e^{\ast}$ are defined by linear projection.

**Note (addendum).** Mathematical completion: Existence and uniqueness of the reverse projection coefficients $(\beta^{\ast}, \alpha^{\ast})$ in (2.50) via `Theorem 2.10` (interchanging $X$ and $Y$) require $𝔼[X^{2}] \lt \infty$, $𝔼[Y^{2}] \lt \infty$, and strict outcome non-degeneracy $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$ (if $Y$ is $ℙ$-almost surely constant, the forward projection of $Y$ on $X$ exists with $\beta = 0$ whenever $\mathop{\mathrm{var}}\nolimits[X] \gt 0$, whereas the reverse design matrix for $(Y, 1)^{\prime}$ is singular).

**Note.** Section 2.27 Reverse Regression. Source passage: Ch_02/Ch_02.md, lines 1569-1575; manuscript p. 46.

---

### Result (2.27 coefficients of reverse regression)

**Depends on:** Definition (2.27 reverse regression), Result (2.26 regression slope in a stable population)

**Regime.** Simple bivariate population projections with the same means and variances in the stable population.

**Delivers.** The forward and reverse slopes both equal the correlation and the intercepts coincide.

**Statement.**
In any event, Galton's finding was that when the variables are standardized, the slope in both projections ( $Y$ on $X$, and $X$ on $Y$ ) equals the correlation and both equations exhibit regression to the mean. It is not a causal relation, but a natural feature of joint distributions.

**Referenced equations:**

$$
    Y=X \beta+\alpha+e \qquad (2.49)
$$

$$
    X=Y \beta^{\ast}+\alpha^{\ast}+e^{\ast} . \qquad (2.50)
$$

**Proof.**
In a stable population we find that

$$
    \begin{gathered}
    \beta^{\ast}=\mathop{\mathrm{corr}}\nolimits(X, Y)=\beta \cr
    \alpha^{\ast}=(1-\beta) \mu=\alpha
    \end{gathered}
$$

which are exactly the same as in the projection of $Y$ on $X$! The intercept and slope have exactly the same values in the forward and reverse projections! [This equality is not particularly imporant; it is an artifact of the assumption that $X$ and $Y$ have the same variances.]

While this algebraic discovery is quite simple, it is counter-intuitive. Instead, a common yet mistaken guess for the form of the reverse regression is to take the equation (2.49), divide through by $\beta$ and rewrite to find the equation

$$
    X=Y \frac{1}{\beta}-\frac{\alpha}{\beta}-\frac{1}{\beta} e \qquad (2.51)
$$

suggesting that the projection of $X$ on $Y$ should have a slope coefficient of $1 / \beta$ instead of $\beta$, and intercept of $-\alpha / \beta$ rather than $\alpha$. What went wrong? Equation (2.51) is perfectly valid because it is a simple manipulation of the valid equation (2.49). The trouble is that (2.51) is neither a CEF nor a linear projection. Inverting a projection (or CEF) does not yield a projection (or CEF). Instead, (2.50) is a valid projection, not (2.51).

**Note (addendum).** Mathematical completion: Assume $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $0 \lt \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$. In general (without equal variances), `Theorem 2.10` gives $\beta = \mathop{\mathrm{cov}}\nolimits(X, Y)/\mathop{\mathrm{var}}\nolimits[X]$ and $\beta^{\ast} = \mathop{\mathrm{cov}}\nolimits(X, Y)/\mathop{\mathrm{var}}\nolimits[Y] = \beta(\mathop{\mathrm{var}}\nolimits[X]/\mathop{\mathrm{var}}\nolimits[Y])$, so the product of the forward and reverse slopes satisfies $\beta\beta^{\ast} = \mathop{\mathrm{corr}}\nolimits(X, Y)^{2} \in [0, 1]$ (`hansen_2022_probabilitystatistics :: Theorem 4.12`)! Consequently, when ${\beta \ne 0}$ (required to divide by $\beta$ in (2.51)), the naive reciprocal $1/\beta$ equals the reverse projection slope $\beta^{\ast}$ if and only if $\mathop{\mathrm{corr}}\nolimits(X, Y)^{2} = 1$, i.e., $\mathop{\mathrm{var}}\nolimits[e] = 0$ ($Y = \alpha + \beta X$ $ℙ$-almost surely), and otherwise $\vert\beta^{\ast}\vert \lt \vert1/\beta\vert$. Explicitly, (2.51) fails to be the linear projection of $X$ on $(Y, 1)^{\prime}$ whenever $\mathop{\mathrm{var}}\nolimits[e] \gt 0$ because its rearranged error $\tilde{e} := -\beta^{-1}e$ violates regressor-error orthogonality: using $Y = X\beta + \alpha + e$ and $\mathop{\mathrm{cov}}\nolimits(X, e) = 0$, $\mathop{\mathrm{cov}}\nolimits(Y, -\beta^{-1}e) = -\beta^{-1}(\beta\mathop{\mathrm{cov}}\nolimits(X, e) + \mathop{\mathrm{var}}\nolimits[e]) = -\beta^{-1}\mathop{\mathrm{var}}\nolimits[e] \ne 0$.

**Note.** The text writes the reverse slope and intercept, then explains why algebraically inverting the original equation does not give the reverse projection. Section 2.27 Reverse Regression. Source passage: Ch_02/Ch_02.md, lines 1595-1595; proof lines 1576-1593; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1636-L1695). Also: [`result_2_27_coefficients_reverse_regression_stable`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1697-L1737)

---

### Result (2.28 linear CEF and linear projection)

**Depends on:** Theorem 2.4, Definition (2.15 linear CEF model), Definition (2.18 linear projection model)

**Regime.** Linear CEF for the forward implication, with the moments required for linear projection. A quadratic CEF with Gaussian regressor supplies the converse counterexample.

**Delivers.** A linear CEF is the best linear projection, and the converse can fail.

**Statement.**
Thus a linear CEF is the best linear projection. However, the converse is not true as the projection error does not necessarily satisfy $𝔼[e \mid X]=0$. Furthermore, the linear projection may be a poor approximation to the CEF.

**Proof.**
From Theorem 2.4.4 we know that the CEF error has the property $𝔼[X e]=0$.

To see these points in a simple example, suppose that the true process is $Y=X+X^{2}$ with $X \sim \mathrm{\nobreakspace N}(0,1)$. In this case the true CEF is $m(x)=x+x^{2}$ and there is no error. Now consider the linear projection of $Y$ on $X$ and a constant, namely the model $Y=\beta X+\alpha+e$. Since $X \sim \mathrm{\nobreakspace N}(0,1)$ then $X$ and $X^{2}$ are uncorrelated and the linear projection takes the form $𝒫[Y \mid X]=X+1$. This is quite different from the true CEF $m(X)=$ $X+X^{2}$. The projection error equals $e=X^{2}-1$ which is a deterministic function of $X$ yet is uncorrelated with $X$. We see in this example that a projection error need not be a CEF error and a linear projection can be a poor approximation to the CEF.

**Note (addendum).** Mathematical completion (second-moment hypothesis for the forward implication and Gaussian moment verification): First, qualify "a linear CEF is the best linear projection" with `Assumption 2.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} \gt 0$, or at least finite second moments for $𝒫[Y \mid X]$ to exist in $L^{2}(ℙ){}$): a linear CEF $m(X) = X^{\prime}\beta _ {0}$ only requires $𝔼\vert Y\vert \lt \infty$ (`Definition (2.15 linear CEF model)`), so if $X \sim \mathrm{Cauchy}(0, 1)$ and $Y \sim \mathrm{N}(0, 1)$ are independent, $m(X) = 0 = X \cdot 0$ is a valid linear CEF ($𝔼\vert Y\vert \lt \infty$) while $𝔼[X^{2}] = \infty$ violates `Assumption 2.1` and $𝑸 _ {X X}$ does not exist. Under `Assumption 2.1`, if $𝔼[Y \mid X] = X^{\prime}\beta _ {0}$ $ℙ$-a.s., then $e = Y - X^{\prime}\beta _ {0} \in L^{2}(ℙ)$ (`Theorem 2.5`) and $𝔼\vert X _ {j}e\vert \le (𝔼[X _ {j}^{2}])^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`), so `Theorem 2.4` part 4 gives $𝔼[X e] = 0$, whence $𝑸 _ {XY} = 𝔼[X(X^{\prime}\beta _ {0} + e)] = 𝑸 _ {XX}\beta _ {0}$ and $𝑸 _ {XX}^{-1}𝑸 _ {XY} = \beta _ {0}$. Second, in the converse counterexample $Y = X + X^{2}$ with $X \sim \mathrm{N}(0, 1)$ on $\tilde{X} = (X, 1)^{\prime}$, standard normal moments $𝔼[X] = 𝔼[X^{3}] = 0$, $𝔼[X^{2}] = 1$, and $𝔼[X^{4}] = 3$ (`hansen_2022_probabilitystatistics :: Theorem 5.4` for the even moments; the odd moments vanish by `hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`) give $𝑸 _ {\tilde{X}\tilde{X}} = 𝑰 _ {2}$ and $𝑸 _ {\tilde{X}Y} = (𝔼[X^{2} + X^{3}],\thinspace 𝔼[X + X^{2}])^{\prime} = (1, 1)^{\prime}$, confirming $𝒫[Y \mid \tilde{X}] = X + 1$ and $e = X^{2} - 1$ with $ℙ[𝔼[e \mid X] = 0] = ℙ[X^{2} = 1] = 0$.

**Note.** Section 2.28 uses part 4 of Theorem 2.4, then gives a counterexample in the following paragraph. The printed reference “Theorem 2.4.4” denotes part 4 of Theorem 2.4. Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1602-1602; proof lines 1601-1601, 1604-1604; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1739-L1762)

---

### Definition (2.29 linear random coefficient model)

**Depends on:** none

**Statement.**
A model which is notationally similar to but conceptually distinct from the linear CEF model is the linear random coefficient model. It takes the form $Y=X^{\prime} \eta$ where the individual-specific coefficient $\eta$ is random and independent of $X$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, $(X, \eta) : \Omega \to ℝ^{k} \times ℝ^{k}$ are measurable random vectors satisfying $\sigma(X) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \sigma(\eta)$ (`Davidson (1994, Theorem 10.21)`); when $X = (\tilde{X}^{\prime}, 1)^{\prime}$ contains an intercept in its $k$-th coordinate as in (2.12), partitioning $\eta = (\tilde{\eta}^{\prime}, \eta _ {k})^{\prime}$ writes $Y = \tilde{X}^{\prime}\tilde{\eta} + \eta _ {k}$, encompassing an additive individual-specific intercept shock $\eta _ {k}$ alongside random slopes $\tilde{\eta}$.

**Note.** Section 2.29 Random Coefficient Model. Source passage: Ch_02/Ch_02.md, lines 1614-1614; manuscript p. 48.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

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

---

### Definition (2.30 potential outcomes model)

**Depends on:** none

**Statement.**
Rubin (1974) developed the **potential outcomes** framework (also known as the **Rubin causal model**) to clarify the issues. Let $Y$ be a scalar outcome (for example, wages) and $D$ be a binary **treatment** (for example, college attendence). The specification of treatment as binary is not essential but simplifies the notation. A flexible model describing the impact of the treatment on the outcome is

$$
    Y=h(D, U) \qquad (2.52)
$$

where $U$ is an ${\ell \times 1}$ unobserved random factor and $h$ is a functional relationship. It is also common to use the simplified notation $Y(0)=h(0, U)$ and $Y(1)=h(1, U)$ for the potential outcomes associated with non-treatment and treatment, respectively. The notation implicitly holds $U$ fixed. The potential outcomes are specific to each individual as they depend on $U$. For example, if $Y$ is an individual's wage, the unobservables $U$ could include characteristics such as the individual's abilities, skills, work ethic, interpersonal connections, and preferences, all of which potentially influence their wage. In our example these factors are summarized by the labels "Jennifer" and "George".

Rubin described the effect as **causal** when we vary $D$ while holding $U$ constant. In our example this means changing an individual's education while holding constant their other attributes.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, assuming $h : \lbrace0, 1\rbrace \times ℝ^{\ell} \to ℝ$ is Borel-measurable and $U : \Omega \to ℝ^{\ell}$ is a random vector, $Y(0) := h(0, U)$ and $Y(1) := h(1, U)$ are measurable random variables; conversely, any measurable Neyman–Rubin potential-outcome pair $(Y(0), Y(1)) : \Omega \to ℝ^{2}$ (Rubin (1974); Tsiatis (2006, Section 13.2)) is canonically represented in the structural form (2.52) by taking $\ell = 2$, $U := (Y(0), Y(1))^{\prime}$, and $h(d, u _ {0}, u _ {1}) := (1 - d)u _ {0} + d u _ {1}$. Writing $Y _ {i} = h(D _ {i}, U _ {i})$ implicitly imposes the Stable Unit Treatment Value Assumption (SUTVA; Rubin (1980)): no cross-unit interference ($Y _ {i}$ depends on $D _ {i}$ alone, not on other units' treatments $D _ {-i}$; cf. Aronow and Samii (2017)) and no hidden versions of treatment.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1656-1664; manuscript p. 49.

**Note (references).** (1) Aronow, P. M. and Samii, C. (2017). "Estimating average causal effects under general interference, with application to a social network experiment." The Annals of Applied Statistics 11(4), 1912-1947. · [DOI 10.1214/16-AOAS1005](https://doi.org/10.1214/16-AOAS1005) (2) Rubin, Donald B. (1974): “Estimating causal effects of treatments in randomized and nonrandomized studies,” *Journal of Educational Psychology*, 66, 688-701. · [DOI 10.1037/h0037350](https://doi.org/10.1037/h0037350) (3) Rubin, Donald B. (1980): “Randomization analysis of experimental data: The Fisher randomization test: Comment,” *Journal of the American Statistical Association*, 75, 591-593. · [DOI 10.2307/2287653](https://doi.org/10.2307/2287653) (4) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7

---

### Definition 2.6

**Depends on:** Definition (2.30 potential outcomes model)

**Statement.**
**Definition 2.6** In the model (2.52) the **causal effect** of $D$ on $Y$ is

$$
    C(U)=Y(1)-Y(0)=h(1, U)-h(0, U), \qquad (2.53)
$$

the change in $Y$ due to treatment while holding $U$ constant.

**Referenced equations:**

$$
    Y=h(D, U) \qquad (2.52)
$$

**Note.** The following paragraph also calls this contrast the structural effect within the model. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1666-1672; manuscript p. 49.

---

### Result (2.30 observation of potential outcomes)

**Depends on:** Definition 2.6, Definition (2.30 potential outcomes model)

**Regime.** Binary treatment with one realized outcome per individual.

**Delivers.** Only the potential outcome corresponding to realized treatment is observed.

**Statement.**
Consequently the causal effect $C(U)$ is unobserved.

**Referenced equations:**

$$
    C(U)=Y(1)-Y(0)=h(1, U)-h(0, U), \qquad (2.53)
$$

**Proof.**
The causal effect of treatment $C(U)$ defined in (2.53) is heterogeneous and random as the potential outcomes $Y(0)$ and $Y(1)$ vary across individuals. Also, we do not observe both $Y(0)$ and $Y(1)$ for a given individual, but rather only the realized value

$$
    Y=\left\lbrace\begin{array}{lll}
    Y(0) & \text { if } & D=0 \cr
    Y(1) & \text { if } & D=1 .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: For binary $D \in \lbrace0, 1\rbrace$, the observation rule writes algebraically as the switching (consistency) identity $Y = (1 - D)Y(0) + D Y(1) = Y(0) + D C(U)$ (Rubin (1974); Holland (1986) "Fundamental Problem of Causal Inference"). For every realization $\omega \in \Omega$, $D(\omega) = 1$ reveals $Y(1)(\omega)$ while censoring $Y(0)(\omega)$, and $D(\omega) = 0$ reveals $Y(0)(\omega)$ while censoring $Y(1)(\omega)$; consequently, neither $C(U)(\omega) = Y(1)(\omega) - Y(0)(\omega)$ at the individual level nor the joint copula of $(Y(0), Y(1))$ (hence $\mathop{\mathrm{var}}\nolimits[C(U)] = \mathop{\mathrm{var}}\nolimits[Y(1)] + \mathop{\mathrm{var}}\nolimits[Y(0)] - 2\mathop{\mathrm{cov}}\nolimits(Y(1), Y(0)){}$) is point-identified from $(Y, D)$ even under random assignment, although the marginal laws of $Y(1)$ and $Y(0)$—and hence linear functionals such as $𝔼[Y(1)] - 𝔼[Y(0)]$—are identified.

**Note.** The paragraph and cases display before Table 2.3 give the observation rule for the two potential outcomes. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1684-1684; proof lines 1676-1683; manuscript p. 50.

**Note (references).** (1) Holland, Paul W. (1986): “Statistics and causal inference,” *Journal of the American Statistical Association*, 81, 945-960. · [DOI 10.1080/01621459.1986.10478354](https://doi.org/10.1080/01621459.1986.10478354) (2) Rubin, Donald B. (1974): “Estimating causal effects of treatments in randomized and nonrandomized studies,” *Journal of Educational Psychology*, 66, 688-701. · [DOI 10.1037/h0037350](https://doi.org/10.1037/h0037350)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1941-L1952)

---

### Definition 2.7

**Depends on:** Definition 2.6, Definition (2.30 potential outcomes model)

**Statement.**
**Definition 2.7** In the model (2.52) the **average causal effect** of $D$ on $Y$ is

$$
    \mathrm{ACE}=𝔼[C(U)]=\int _ {ℝ^{\ell}} C(u) f(u) d u
$$

where $f(u)$ is the density of $U$.

**Referenced equations:**

$$
    Y=h(D, U) \qquad (2.52)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\mathrm{ACE} = 𝔼[C(U)] \in ℝ$ requires only $𝔼\vert C(U)\vert \lt \infty$ (sufficiently $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$, under which linearity gives $\mathrm{ACE} = 𝔼[Y(1)] - 𝔼[Y(0)]$) and does *not* require $U$ to admit a Lebesgue density $f(u)$ on $ℝ^{\ell}$ (for example, in the Jennifer-and-George population immediately below, $U$ has a two-point discrete distribution): for any probability law $ℙ _ {U}$ on $(ℝ^{\ell}, ℬ(ℝ^{\ell}))$, $\mathrm{ACE} = \int _ {\Omega} (Y(1) - Y(0))\thinspace dℙ = \int _ {ℝ^{\ell}} C(u)\thinspace dℙ _ {U}(u)$.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1697-1703; manuscript p. 50.

---

### Result (2.30 random assignment and average causal effect)

**Depends on:** Definition 2.7, Definition (2.30 potential outcomes model)

**Regime.** Binary treatment assigned independently of the unobserved factor, with the expectations in the comparison defined.

**Delivers.** The difference in mean outcomes across treatment groups equals the average causal effect under independent assignment.

**Statement.**
To estimate the ACE a reasonable starting place is to compare average $Y$ for treated and untreated individuals. In our example this is the difference between the average wage among college graduates and high school graduates. This is the same as the coefficient in a regression of the outcome $Y$ on the treatment $D$. Does this equal the ACE?

The answer depends on the relationship between treatment $D$ and the unobserved component $U$. If $D$ is randomly assigned as in an experiment then $D$ and $U$ are independent and the regression coefficient equals the ACE. However, if $D$ and $U$ are dependent then the regression coefficient and ACE are different.

**Proof.**
To see this, observe that the difference between the average outcomes of the treated and untreated populations are

$$
    𝔼[Y \mid D=1]-𝔼[Y \mid D=0]=\int _ {ℝ^{\ell}} h(1, u) f(u \mid D=1) d u-\int _ {ℝ^{\ell}} h(1, u) f(u \mid D=0) d u
$$

where $f(u \mid D)$ is the conditional density of $U$ given $D$. If $U$ is independent of $D$ then $f(u \mid D)=f(u)$ and the above expression equals $\int _ {ℝ^{\ell}}(h(1, u)-h(0, u)) f(u) d u=$ ACE. However, if $U$ and $D$ are dependent this equality fails.

**Note (printed slip).** In the display for E[Y &#124; D = 1] − E[Y &#124; D = 0] the second integral is printed as ∫ h(1, u) f(u &#124; D = 0) du. Read ∫ h(0, u) f(u &#124; D = 0) du, as the next sentence requires (it obtains ∫ (h(1, u) − h(0, u)) f(u) du under independence).

**Note (addendum).** Mathematical completion (overlap/integrability hypotheses, density-free proof, and exact selection-bias decomposition): Complementing the printed-slip note ($h(0, u)$ in the second integral), make three foundational points explicit (Tsiatis (2006, Section 13.2); Freedman (2008, Theorem 1)): (1) *Exact hypotheses*: Assume $D \in \lbrace0, 1\rbrace$ satisfies non-degenerate overlap $0 \lt p := ℙ[D = 1] \lt 1$ (if $p \in \lbrace0, 1\rbrace$, one group mean is undefined and $(D, 1)^{\prime}$ has singular second-moment matrix) and $𝔼\vert Y(0)\vert \lt \infty$, $𝔼\vert Y(1)\vert \lt \infty$ (plus $𝔼[Y^{2}] \lt \infty$ to invoke `Theorem 2.10` for linear projection, though $\mathrm{cov}(D, Y)/\mathop{\mathrm{var}}\nolimits[D] = (𝔼[DY] - p𝔼[Y])/[p(1 - p)] = 𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0]$ holds under $𝔼\vert Y\vert \lt \infty$ whenever an intercept is included in the regression of $Y$ on $(D, 1)^{\prime}$!). (2) *Measure-theoretic proof and exact selection-bias decomposition without densities*: Using $Y = (1 - D)Y(0) + D Y(1)$, $D Y = D Y(1)$ gives $𝔼[Y \mid D = 1] = 𝔼[DY]/p = 𝔼[Y(1) \mid D = 1]$ and $(1 - D)Y = (1 - D)Y(0)$ gives $𝔼[Y \mid D = 0] = 𝔼[(1 - D)Y]/(1 - p) = 𝔼[Y(0) \mid D = 0]$. Adding and subtracting $𝔼[Y(0) \mid D = 1]$ yields the universal decomposition $𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0]$ ${} = \mathrm{ATT} + (𝔼[Y(0) \mid D = 1] - 𝔼[Y(0) \mid D = 0])$ ${} = \mathrm{ACE} + (1 - p)(\mathrm{ATT} - \mathrm{ATU}) + (𝔼[Y(0) \mid D = 1] - 𝔼[Y(0) \mid D = 0])$, where $\mathrm{ATT} := 𝔼[Y(1) - Y(0) \mid D = 1]$ is the average treatment effect on the treated, $\mathrm{ATU} := 𝔼[Y(1) - Y(0) \mid D = 0]$, and $𝔼[Y(0) \mid D = 1] - 𝔼[Y(0) \mid D = 0]$ is baseline selection bias. (3) *Sufficiency of* $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D$: Under $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U$ (or the weaker potential-outcome independence $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D$, or even mean independence $𝔼[Y(d) \mid D] = 𝔼[Y(d)]$ for $d \in \lbrace0, 1\rbrace$), `hansen_2022_probabilitystatistics :: Theorem 4.5` (under independence) or `Theorem 2.3` with `Theorem 2.1` (under mean independence, via $𝔼[DY(1)] = 𝔼[D\thinspace 𝔼[Y(1) \mid D]]$) gives $𝔼[D Y(1)] = p𝔼[Y(1)]$ and $𝔼[(1 - D)Y(0)] = (1 - p)𝔼[Y(0)]$, so both baseline selection bias and $\mathrm{ATT} - \mathrm{ATU}$ vanish and $𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0] = \mathrm{ACE}$ for arbitrary (discrete, continuous, or mixed) laws of $U$. Conversely, the text's claim that the regression coefficient and $\mathrm{ACE}$ differ whenever $D$ and $U$ are dependent holds only generically: with $U = (U _ {1}, U _ {2})$ for independent $U _ {1}, U _ {2} \sim \mathrm{N}(0, 1)$, $h(d, u) = d + u _ {1}$ and $D = \mathbb{1}\lbrace U _ {2} \gt 0\rbrace$, $D$ and $U$ are dependent, yet $(Y(0), Y(1)) = (U _ {1}, 1 + U _ {1}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D$, so $𝔼[Y \mid D = 1] - 𝔼[Y \mid D = 0] = \mathrm{ACE} = 1$.

**Note.** The text integrates the two group means against the treatment-specific densities and then invokes independence. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1707-1709; proof lines 1710-1716; manuscript p. 50.

**Note (references).** (1) Freedman, D. A. (2008). "On regression adjustments to experimental data." Advances in Applied Mathematics 40, 180-193. https://doi.org/10.1016/j.aam.2006.12.003 (Freedman 2008a in Lin (2013)). (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1954-L2081). Also: [`result_2_30_random_assignment_average_causal_meanIndep`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2083-L2122)

---

### Definition (2.30 potential outcomes with covariates)

**Depends on:** Definition (2.30 potential outcomes model)

**Statement.**
Suppose that the observables include a set of covariates $X$ in addition to the outcome $Y$ and treatment $D$. We extend the potential outcomes model (2.52) to include $X$ :

$$
    Y=h(D, X, U) . \qquad (2.54)
$$

**Referenced equations:**

$$
    Y=h(D, U) \qquad (2.52)
$$

**Note (addendum).** Mathematical completion: Assumes $h : \lbrace0, 1\rbrace \times ℝ^{k} \times ℝ^{\ell} \to ℝ$ is Borel-measurable so $Y(d) := h(d, X, U)$ ($d \in \lbrace0, 1\rbrace$) are random variables, and crucially assumes the covariates $X$ are *pre-treatment* (unaffected by $D$, i.e., potential covariates satisfy $X(1) = X(0) = X$; if $X = X(D)$ is a post-treatment variable affected by $D$, holding $X$ fixed in $h(1, X, U) - h(0, X, U)$ masks indirect causal channels and introduces post-treatment collider bias even under randomized $D$).

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1733-1737; manuscript p. 51.

---

### Definition 2.8

**Depends on:** Definition (2.30 potential outcomes with covariates), Definition (2.6 conditional density)

**Statement.**
**Definition 2.8** In the model (2.54) the **causal effect** of $D$ on $Y$ is

$$
    C(X, U)=h(1, X, U)-h(0, X, U),
$$

the change in $Y$ due to treatment holding $X$ and $U$ constant.
The **conditional average causal effect** of $D$ on $Y$ conditional on $X=x$ is

$$
    \mathop{\mathrm{ACE}}\nolimits(x)=𝔼[C(X, U) \mid X=x]=\int _ {ℝ^{\ell}} C(x, u) f(u \mid x) d u
$$

where $f(u \mid x)$ is the conditional density of $U$ given $X$.
The **unconditional average causal effect** of $D$ on $Y$ is

$$
    \mathrm{ACE}=𝔼[C(X, U)]=\int \mathop{\mathrm{ACE}}\nolimits(x) f(x) d x
$$

where $f(x)$ is the density of $X$.

**Referenced equations:**

$$
    Y=h(D, X, U) . \qquad (2.54)
$$

**Note (addendum).** Mathematical completion: Generalizing beyond density-bearing $(X, U)$ (so `Definition 2.8` covers discrete covariates and types as in `Example (2.30 conditioning on test scores)`), assume $𝔼\vert C(X, U)\vert \lt \infty$ (sufficiently $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$). Then `Theorem 2.13` defines $\mathrm{ACE}(X) := 𝔼[C(X, U) \mid X] = 𝔼[Y(1) - Y(0) \mid X] \in L^{1}(ℙ)$ uniquely up to $ℙ _ {X}$-null sets for *any* joint distribution of $(X, U)$, and `Theorem 2.1` yields $\mathrm{ACE} = 𝔼[C(X, U)] = 𝔼[\mathrm{ACE}(X)] = \int _ {ℝ^{k}} \mathrm{ACE}(x)\thinspace dℙ _ {X}(x)$ without requiring marginal or conditional Lebesgue densities $f(x), f(u \mid x)$.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1741-1761; manuscript p. 52.

---

### Definition 2.9

**Depends on:** Definition (2.30 potential outcomes with covariates)

**Statement.**
**Definition 2.9 Conditional Independence Assumption (CIA)**. Conditional on $X$, the random variables $D$ and $U$ are statistically independent.

**Note (addendum).** Mathematical completion: In measure-theoretic probability (`Causalean` / Kallenberg (2021, Chapter 8)), conditional independence $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ on $(\Omega, ℱ, ℙ)$ means that for all Borel sets $A \in ℬ(ℝ)$ and $B \in ℬ(ℝ^{\ell})$, $ℙ[D \in A,\thinspace U \in B \mid X] = ℙ[D \in A \mid X]\thinspace ℙ[U \in B \mid X]$ $ℙ$-almost surely (where $ℙ[E \mid X] := 𝔼[\mathbb{1} _ {E} \mid X]$); for binary $D \in \lbrace0, 1\rbrace$, this is equivalent to $ℙ[D = 1 \mid X, U] = ℙ[D = 1 \mid X]$ $ℙ$-almost surely. Because $Y(d) = h(d, X, U)$ is $\sigma(X, U)$-measurable for $d \in \lbrace0, 1\rbrace$, $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ implies conditional unconfoundedness $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D \mid X$ (Rosenbaum and Rubin (1983); Tsiatis (2006, Section 13.3)). Note that $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ neither implies nor is implied by marginal independence $D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U$.

**Note.** In this model D denotes treatment, X the observed covariates, and U the unobserved component. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1767-1767; manuscript p. 52.

**Note (references).** (1) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1) (2) Rosenbaum, Paul R. and Donald B. Rubin (1983): “The central role of the propensity score in observational studies for causal effects,” *Biometrika*, 70, 41-55. · [DOI 10.1093/biomet/70.1.41](https://doi.org/10.1093/biomet/70.1.41) (3) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7

---

### Theorem 2.12

**Depends on:** Definition (2.30 potential outcomes with covariates), Definition 2.8, Definition 2.9, Definition (2.14 regression derivative)

**Regime.** Structural potential outcomes model with binary treatment and conditional independence given X. No additional moment condition stated. Inherited: Definition 2.9.

**Delivers.** Identification of the conditional average causal effect by the regression difference between treatment levels.

**Statement.**
**Theorem 2.12** In the structural model (2.54), the Conditional Independence Assumption implies $\nabla m(d, x)=\mathrm{ACE}(x)$, that the regression derivative with respect to treatment equals the conditional ACE.

**Referenced equations:**

$$
    Y=h(D, X, U) . \qquad (2.54)
$$

**Proof.**
The CIA implies that the conditional density of $U$ given $(D, X)$ only depends on $X$, thus $f(u \mid D, X)=$ $f(u \mid X)$. This implies that the regression of $Y$ on $(D, X)$ equals

$$
    \begin{aligned}
    m(d, x) & =𝔼[Y \mid D=d, X=x] \cr
    & =𝔼[h(d, x, U) \mid D=d, X=x] \cr
    & =\int h(d, x, u) f(u \mid x) d u .
    \end{aligned}
$$

Under the CIA the treatment effect measured by the regression is

$$
    \begin{aligned}
    \nabla m(d, x) & =m(1, x)-m(0, x) \cr
    & =\int h(1, x, u) f(u \mid x) d u-\int h(0, x, u) f(u \mid x) d u \cr
    & =\int C(x, u) f(u \mid x) d u \cr
    & =\mathop{\mathrm{ACE}}\nolimits(x). \qquad (2.55)
    \end{aligned}
$$

This is the conditional ACE. Thus under the CIA the regression coefficient equals the ACE.

We deduce that the regression of $Y$ on $(D, X)$ reveals the causal impact of treatment when the CIA holds. This means that regression analysis can be interpreted causally when we can make the case that the regressors $X$ are sufficient to control for factors which are correlated with treatment.

**Note (addendum).** Mathematical completion (strict overlap & integrability hypotheses, overlap-failure counterexample, general measure-theoretic proof, and variance-weighted linear projection): Three essential completions make `Theorem 2.12` Lean-4-ready (Rosenbaum and Rubin (1983, Theorem 4, with balancing score $b(x) = x$); Tsiatis (2006, Section 13.3)): (1) *Omitted hypotheses and counterexample*: In addition to `Definition 2.9` ($D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$, or the weaker conditional mean independence $𝔼[Y(d) \mid D, X] = 𝔼[Y(d) \mid X]$ $ℙ$-a.s. for $d \in \lbrace0, 1\rbrace$ where $Y(d) := h(d, X, U){}$), well-posedness and identification require (a) integrability $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$ (so $𝔼\vert Y\vert \le 𝔼\vert Y(0)\vert + 𝔼\vert Y(1)\vert \lt \infty$), and (b) *strict overlap (positivity)* $0 \lt p(X) \lt 1$ $ℙ$-almost surely for the propensity score $p(X) := ℙ[D = 1 \mid X] = 𝔼[D \mid X]$! Counterexample when overlap is omitted: let $X \sim \mathrm{N}(0, 1)$, $U \sim \mathrm{N}(0, 1)$ independent of $X$, $Y(d) = X + U + d(1 + X^{2})$, and deterministic assignment $D := \mathbb{1}\lbrace X \gt 0\rbrace$; conditional on $X$, $D$ is constant and therefore *trivially* independent of $U$ ($D {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} U \mid X$ holds!), yet for $x \gt 0$ we have $p(x) = 1$ so $\lbrace D = 0, X \gt 0\rbrace$ has probability ${0}$ and $m(0, x) = 𝔼[Y \mid D = 0, X = x]$ is completely arbitrary on $(0, \infty)$ (`Theorem 2.13`), while $m(1, x)$ is arbitrary on $(-\infty, 0]$, leaving $\mathrm{ACE}(x)$ unidentified everywhere! (2) *General measure-theoretic proof without densities*: Assume $𝔼\vert Y(0)\vert \lt \infty$, $𝔼\vert Y(1)\vert \lt \infty$, $(Y(0), Y(1)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} D \mid X$, and $0 \lt p(X) \lt 1$ $ℙ$-a.s. By `Definition 2.9` (extended from indicators $B \in ℬ(ℝ)$ to $Y(1) = Y(1)^{+} - Y(1)^{-} \in L^{1}(ℙ)$ via simple functions and conditional monotone convergence; Davidson (1994, Theorem 10.15)), $𝔼[DY(1) \mid X] = 𝔼[D \mid X]𝔼[Y(1) \mid X] = p(X)𝔼[Y(1) \mid X]$ $ℙ$-a.s. Simultaneously, since $D \in \lbrace0, 1\rbrace$ gives $Y = (1 - D)Y(0) + D Y(1)$, $D Y = D Y(1)$, and $m(D, X) := 𝔼[Y \mid D, X] = (1 - D)m(0, X) + Dm(1, X)$ $ℙ$-a.s., `Theorem 2.2` and `Theorem 2.3` yield $𝔼[DY(1) \mid X] = 𝔼[DY \mid X] = 𝔼[𝔼[DY \mid D, X] \mid X] = 𝔼[Dm(D, X) \mid X] = 𝔼[Dm(1, X) \mid X] = p(X)m(1, X)$ $ℙ$-a.s. Dividing by $p(X) \gt 0$ $ℙ$-a.s. gives $m(1, X) = 𝔼[Y(1) \mid X]$ $ℙ$-a.s.; symmetrically, $𝔼[(1 - D)Y(0) \mid X] = (1 - p(X))𝔼[Y(0) \mid X] = (1 - p(X))m(0, X)$ divided by $1 - p(X) \gt 0$ $ℙ$-a.s. gives $m(0, X) = 𝔼[Y(0) \mid X]$ $ℙ$-a.s. Subtracting yields $\nabla _ {D} m(d, X) = m(1, X) - m(0, X) = 𝔼[Y(1) - Y(0) \mid X] = \mathrm{ACE}(X)$ $ℙ$-a.s. (`Theorem 2.1` then identifies $\mathrm{ACE} = 𝔼[m(1, X) - m(0, X)]$, and under $p(X) \lt 1$ $ℙ$-a.s. with $ℙ[D = 1] \gt 0$, $\mathrm{ATT} = 𝔼[m(1, X) - m(0, X) \mid D = 1]$). (3) *Nonparametric CEF vs additive linear projection*: Caution that the proof's sentence "under the CIA the regression coefficient equals the ACE" applies to the nonparametric CEF contrast $m(1, x) - m(0, x) = \mathrm{ACE}(x)$ (or constant-effect linear CEFs), whereas in an *additive* linear projection $Y = D\beta _ {D} + X^{\prime}\beta _ {X} + e$ (with ${1}$ in $X$, under `Assumption 2.1`) when $\mathrm{ACE}(X)$ varies with $X$ and $p(X) = 𝒫[D \mid X]$ is linear in $X$ (e.g. saturated covariates), `Result (2.23 coefficient decomposition)` (FWL) gives $(D - p(X))$ orthogonal to $X$ and hence $\beta _ {D} = \frac{𝔼[(D - p(X))Y]}{𝔼[(D - p(X))^{2}]} = \frac{𝔼[𝔼[(D - p(X))(m(0, X) + D\thinspace\mathrm{ACE}(X)) \mid X]]}{𝔼[\mathop{\mathrm{var}}\nolimits(D \mid X)]} = \frac{𝔼[p(X)(1 - p(X))\thinspace\mathrm{ACE}(X)]}{𝔼[p(X)(1 - p(X))]}$, a conditional-treatment-variance-weighted average of $\mathrm{ACE}(X)$ rather than $\mathrm{ACE}$ (Angrist (1998, Theorem 1); Aronow and Samii (2016, Theorem 1); cf. Lin (2013, Theorem 1; completely randomized design) for recovering $\mathrm{ACE}$ via demeaned $D(X - 𝔼[X])$ interactions).

**Note.** The argument immediately before the box conditions on the covariates, then differences the two treatment-specific expectations. Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1794-1794; proof lines 1769-1792; manuscript p. 53.

**Note (references).** (1) Angrist, Joshua D. (1998): “Estimating the labor market impact of voluntary military service using Social Security data on military applicants,” *Econometrica*, 66, 249-288. · [DOI 10.2307/2998558](https://doi.org/10.2307/2998558) (2) Aronow, Peter M. and Cyrus Samii (2016): “Does regression produce representative estimates of causal effects?” *American Journal of Political Science*, 60, 250-267. · [DOI 10.1111/ajps.12185](https://doi.org/10.1111/ajps.12185) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Lin, W. (2013). "Agnostic notes on regression adjustments to experimental data: Reexamining Freedman's critique." The Annals of Applied Statistics 7(1), 295-318. · [DOI 10.1214/12-AOAS583](https://doi.org/10.1214/12-AOAS583) (5) Rosenbaum, Paul R. and Donald B. Rubin (1983): “The central role of the propensity score in observational studies for causal effects,” *Biometrika*, 70, 41-55. · [DOI 10.1093/biomet/70.1.41](https://doi.org/10.1093/biomet/70.1.41) (6) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2154-L2348). Also: [`theorem_2_12_meanIndep`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2350-L2587)

---

### Theorem 2.13

**Depends on:** none

**Regime.** Arbitrary joint distribution with E&#124;Y&#124; finite.

**Delivers.** Existence of conditional expectation and uniqueness up to sets of probability zero.

**Statement.**
**Theorem 2.13 Existence of the Conditional Expectation**
If $𝔼\vert Y\vert\lt\infty$ then there exists a function $m(x)$ such that for all sets $𝒳$ for which $ℙ[X \in 𝒳]$ is defined,

$$
    𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y]=𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)] . \qquad (2.57)
$$

The function $m(X)$ is almost everywhere unique, in the sense that if $h(x)$ satisfies (2.57), then there is a set $S$ such that $ℙ[S]=1$ and $m(x)=h(x)$ for $x \in S$. The function $m(x)$ is called the **conditional expectation** and is written $m(x)=𝔼[Y \mid X=x]$.

See, for example, Ash (1972), Theorem 6.3.3.

**Proof.** Not proved in source. The book says: "See, for example, Ash (1972), Theorem 6.3.3."

**Note (addendum).** Mathematical completion (exact Borel measurability domains and self-contained Radon–Nikodym proof): First, make all domains explicit for Lean 4 / `Mathlib` (`MeasureTheory.condExp` + Doob–Dynkin factorization; Ash (1972, Theorem 6.3.3), Bass (2024, Theorem 13.4), Davidson (1994, Theorem 10.5), `hansen_2022_probabilitystatistics :: Theorem 4.26`): on $(\Omega, ℱ, ℙ)$ with $Y : (\Omega, ℱ) \to (ℝ, ℬ(ℝ))$ satisfying $𝔼\vert Y\vert \lt \infty$ (necessary, since taking $𝒳 = ℝ^{k}$ in (2.57) requires $𝔼[Y]$ to exist, failing for $Y \sim \mathrm{Cauchy}(0, 1){}$) and $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$, the family of sets $𝒳$ in (2.57) is the Borel $\sigma$-algebra $ℬ(ℝ^{k})$, $m : ℝ^{k} \to ℝ$ (and any competing $h : ℝ^{k} \to ℝ$) is required to be $ℬ(ℝ^{k})$-measurable with $m(X) \in L^{1}(ℙ)$, and in the uniqueness statement $S \in ℬ(ℝ^{k})$ is a Borel subset of $ℝ^{k}$ satisfying $ℙ[X \in S] = ℙ _ {X}(S) = 1$ (abbreviated as $ℙ[S] = 1$ in the text; also note a minor typo in "The function $m(X)$ is almost everywhere unique": read $m(x)$ on $ℝ^{k}$ modulo $ℙ _ {X}$-null sets, or $m(X)$ on $\Omega$ modulo $ℙ$-null sets). *Self-contained proof*: Decompose $Y = Y^{+} - Y^{-}$ with $Y^{\pm} := \max(\pm Y, 0) \ge 0$ and $𝔼[Y^{+}] + 𝔼[Y^{-}] = 𝔼\vert Y\vert \lt \infty$. On $(ℝ^{k}, ℬ(ℝ^{k}))$, define the pushforward probability measure $ℙ _ {X}(𝒳) := ℙ[X \in 𝒳]$ and set functions $\nu^{\pm}(𝒳) := 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y^{\pm}] \in [0, 𝔼[Y^{\pm}]]$. For any countable disjoint sequence $\lbrace 𝒳 _ {n}\rbrace _ {n=1}^{\infty} \subset ℬ(ℝ^{k})$, $\sum _ {n=1}^{N} \mathbb{1}\lbrace X \in 𝒳 _ {n}\rbrace Y^{\pm} \uparrow \mathbb{1}\lbrace X \in \bigsqcup _ {n=1}^{\infty} 𝒳 _ {n}\rbrace Y^{\pm}$, so the Monotone Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.25`) establishes countable additivity, making $\nu^{+}$ and $\nu^{-}$ finite nonnegative Borel measures on $(ℝ^{k}, ℬ(ℝ^{k}))$. Whenever $ℙ _ {X}(𝒳) = 0$, $\mathbb{1}\lbrace X \in 𝒳\rbrace = 0$ $ℙ$-a.s. and hence $\mathbb{1}\lbrace X \in 𝒳\rbrace Y^{\pm} = 0$ $ℙ$-a.s., giving $\nu^{\pm}(𝒳) = 0$; thus $\nu^{+} \ll ℙ _ {X}$ and $\nu^{-} \ll ℙ _ {X}$. By the Radon–Nikodym theorem (Bass (2024, Theorem 13.4); Ash (1972, Theorem 2.2.2)), there exist nonnegative $ℬ(ℝ^{k})$-measurable functions $m^{+}, m^{-} \in L^{1}(ℝ^{k}, ℬ(ℝ^{k}), ℙ _ {X})$ (real-valued everywhere after setting $m^{\pm} := 0$ on the $ℙ _ {X}$-null set $\lbrace m^{+} = \infty\rbrace \cup \lbrace m^{-} = \infty\rbrace$) such that $\nu^{\pm}(𝒳) = \int _ {𝒳} m^{\pm}(x)\thinspace dℙ _ {X}(x) = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m^{\pm}(X)]$ for all $𝒳 \in ℬ(ℝ^{k})$. Setting $m(x) := m^{+}(x) - m^{-}(x)$ yields a $ℬ(ℝ^{k})$-measurable function with $𝔼\vert m(X)\vert \le 𝔼[m^{+}(X)] + 𝔼[m^{-}(X)] = 𝔼\vert Y\vert \lt \infty$ satisfying $𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y] = \nu^{+}(𝒳) - \nu^{-}(𝒳) = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)]$ for all $𝒳 \in ℬ(ℝ^{k})$. For uniqueness, if $h : ℝ^{k} \to ℝ$ is $ℬ(ℝ^{k})$-measurable with $𝔼\vert h(X)\vert \lt \infty$ and satisfies (2.57), then on $𝒳 _ {+} := \lbrace x \in ℝ^{k} : m(x) \gt h(x)\rbrace \in ℬ(ℝ^{k})$ we have $\int _ {𝒳 _ {+}} (m(x) - h(x))\thinspace dℙ _ {X}(x) = 𝔼[\mathbb{1}\lbrace X \in 𝒳 _ {+}\rbrace(m(X) - h(X))] = 0$ with $m - h \gt 0$ on $𝒳 _ {+}$, forcing $ℙ _ {X}(𝒳 _ {+}) = 0$ (since $𝒳 _ {+} = \bigcup _ {n=1}^{\infty}\lbrace m - h \ge 1/n\rbrace$ and $n^{-1}ℙ _ {X}(\lbrace m - h \ge 1/n\rbrace) \le 0$); symmetrically $ℙ _ {X}(\lbrace m \lt h\rbrace) = 0$, so $S := \lbrace x \in ℝ^{k} : m(x) = h(x)\rbrace \in ℬ(ℝ^{k})$ satisfies $ℙ[X \in S] = ℙ _ {X}(S) = 1$.

**Note.** Section 2.31 Existence and Uniqueness of the Conditional Expectation. Source passage: Ch_02/Ch_02.md, lines 1837-1846; manuscript p. 54.

**Note (references).** (1) Ash, Robert B. (1972): *Real Analysis and Probability*, Academic Press. · [DOI 10.1016/C2013-0-06164-6](https://doi.org/10.1016/C2013-0-06164-6) (2) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2589-L2632)

---

### Definition 2.10

**Depends on:** none

**Statement.**
**Definition 2.10** A parameter $\theta \in ℝ$ is identified on $ℱ$ if for all $F \in ℱ$, there is a uniquely determined value of $\theta$.

**Note (addendum).** Mathematical completion: In structural econometrics (`hansen_2022_probabilitystatistics :: Definition 4.23`; Koopmans and Reiersol (1950); Lewbel (2019)), let $𝒮$ be the space of admissible underlying data-generating structures $s$ (e.g., latent uncensored distributions in `Example (2.32 top-coded income)` or potential-outcome laws in Section 2.30), let $M : 𝒮 \to ℱ := M(𝒮)$ map each structure $s$ to the observable data distribution $F = M(s)$, and let $\tau : 𝒮 \to \Theta$ map $s$ to the parameter of interest $\theta = \tau(s)$ (where $\Theta$ may be $ℝ$, $ℝ^{k}$, or a function space such as $L^{1}(ℙ _ {X})$ in `Theorem 2.14`). Point-identification of $\theta$ on $𝒮$ means $M(s _ {1}) = M(s _ {2}) \implies \tau(s _ {1}) = \tau(s _ {2})$ for all $s _ {1}, s _ {2} \in 𝒮$, which holds if and only if there exists a well-defined single-valued functional $g : ℱ \to \Theta$ satisfying $\theta = g(F)$ whenever $F = M(s)$.

**Note.** Here F is the distribution of the observed data and the script F denotes the collection of such distributions. Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1858-1858; manuscript p. 55.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koopmans, Tjalling C. and Olav Reiersøl (1950): “The identification of structural characteristics,” *The Annals of Mathematical Statistics*, 21, 165-181. · [DOI 10.1214/aoms/1177729837](https://doi.org/10.1214/aoms/1177729837) (3) Lewbel, Arthur (2019): “The identification zoo: Meanings of identification in econometrics,” *Journal of Economic Literature*, 57, 835-903. · [DOI 10.1257/jel.20181361](https://doi.org/10.1257/jel.20181361)

---

### Theorem 2.14

**Depends on:** Definition 2.10, Theorem 2.13

**Regime.** Arbitrary joint distribution with E&#124;Y&#124; finite.

**Delivers.** Almost-everywhere identification of the conditional expectation.

**Statement.**
**Theorem 2.14 Identification of the Conditional Expectation**
If $𝔼\vert Y\vert\lt\infty$, the conditional expectation $m(x)=𝔼[Y \mid X=x]$ is identified almost everywhere.

**Proof.**
Next, consider the conditional expectation. Theorem 2.13 demonstrates that $𝔼\vert Y\vert\lt\infty$ is a sufficient condition for identification.

**Note (addendum).** Mathematical completion: On the observable joint-distribution class $ℱ := \lbrace F _ {Y, X} \text{ on } ℝ \times ℝ^{k} : \int _ {ℝ \times ℝ^{k}} \vert y\vert\thinspace dF _ {Y, X}(y, x) \lt \infty\rbrace$ (`hansen_2022_probabilitystatistics :: Theorem 4.27`), the joint CDF $F _ {Y, X}$ uniquely determines the joint Borel law $ℙ _ {Y, X}$ on $ℬ(ℝ \times ℝ^{k})$, hence uniquely determines the marginal law $ℙ _ {X}$ and the map $𝒳 \mapsto \int _ {ℝ \times 𝒳} y\thinspace dℙ _ {Y, X}(y, x) = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y]$ for all $𝒳 \in ℬ(ℝ^{k})$. By `Theorem 2.13`, $F _ {Y, X} \in ℱ$ therefore uniquely identifies the equivalence class $[m] \in L^{1}(ℝ^{k}, ℬ(ℝ^{k}), ℙ _ {X})$ of $m(x) = 𝔼[Y \mid X = x]$ modulo $ℙ _ {X}$-null sets. Note the sharp pointwise distinction: at any single point $x _ {0} \in ℝ^{k}$ with $ℙ[X = x _ {0}] = 0$, the scalar value $m(x _ {0}) \in ℝ$ is *not* identified on $ℱ$ (changing $m(x _ {0})$ at one non-atomic point preserves (2.57)) unless $ℱ$ is further restricted to laws with $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ admitting a version of $m$ continuous at $x _ {0}$ (if $m _ {1}, m _ {2}$ are continuous at $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ and $m _ {1}(x _ {0}) \ne m _ {2}(x _ {0})$, then $\vert m _ {1} - m _ {2}\vert \gt 0$ on an open ball $B(x _ {0}, \delta)$ of positive $ℙ _ {X}$-measure, contradicting $ℙ _ {X}(m _ {1} = m _ {2}) = 1$).

**Note.** The sentence immediately before the box invokes almost-everywhere uniqueness from Theorem 2.13. Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1866-1867; proof lines 1864-1864; manuscript p. 55.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2658-L2715)

---

### Definition (2.32 parametric identification)

**Depends on:** Definition 2.10

**Statement.**
This is often called **parametric identification** as identification is restricted to a parametric class of distributions.

**Note (addendum).** Mathematical completion: Formally, given a structural observation map $M : 𝒮 \to ℱ _ {\mathrm{obs}}$ that is non-injective on the nonparametric model $𝒮$, parametric identification restricts $𝒮$ to a finite-dimensional indexed subfamily $𝒮 _ {\Theta} = \lbrace s _ {\vartheta} : \vartheta \in \Theta\rbrace \subset 𝒮$ ($\Theta \subseteq ℝ^{m}$) on which $\vartheta \mapsto M(s _ {\vartheta})$ is injective (so $M(s _ {\vartheta _ {1}}) = M(s _ {\vartheta _ {2}}) \implies \vartheta _ {1} = \vartheta _ {2}$).

**Note.** The restriction is to a specified parametric class of distributions. The preceding illustration uses the normal family for censored outcomes. Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1891-1891; manuscript p. 56.

---

### Definition (2.32 nonparametric identification)

**Depends on:** Definition 2.10

**Statement.**
This is often called **nonparametric identification** as the parameters are identified without restriction to a parametric class.

**Note.** The preceding illustration concerns quantiles identified from a censored distribution. Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1895-1895; manuscript p. 56.

---

[Previous part](part_03.md) · End of [`ch02`](../ch02.md)
