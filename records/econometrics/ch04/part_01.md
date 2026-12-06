[Econometrics: records](../README.md) / [`ch04`](../ch04.md) / part 1 of 6

### Definition (4.2 random sample)

**Depends on:** Assumption 3.1

**Statement.**
The simplest context is when the observations are mutually independent in which case we say that they are **independent and identically distributed** or **i.i.d.** It is also common to describe i.i.d. observations as a **random sample**.

**Note (addendum).** Mathematical completion: In `Mathlib` / `StatLean` (`ProbabilityTheory.iIndepFun`), mutual independence of $n \ge 1$ observation pairs $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ taking values in $ℝ \times ℝ^{k}$ means their joint pushforward law on $(ℝ \times ℝ^{k})^{n}$ equals the $n$-fold product measure $P _ {Y,X}^{\otimes n}$ (`hansen_2022_probabilitystatistics :: Definition 6.1`, `hansen_2022_probabilitystatistics :: Definition 6.2`), where $P _ {Y,X}$ is the common marginal distribution from `Assumption 3.1`. Mutual independence is strictly stronger than the pairwise independence ($i \ne j$) discussed after `Assumption 4.1` whenever $n \ge 3$: for independent Rademacher signs $W _ {1}, W _ {2} \in \lbrace\pm 1\rbrace$ and $W _ {3} = W _ {1}W _ {2}$, any two coordinates are independent yet $(W _ {1}, W _ {2}, W _ {3})$ is not mutually independent.

**Note.** Section 4.2 uses the identical marginal distributions specified in Assumption 3.1. Section 4.2 Random Sampling. Source passage: Ch_04/Ch_04.md, lines 13-13; manuscript p. 98.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Assumption 4.1

**Depends on:** Definition (4.2 random sample)

**Regime.** i.i.d. observation pairs.

**Statement.**
**Assumption 4.1** The random variables $\left\lbrace\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {i}, X _ {i}\right), \ldots,\left(Y _ {n}, X _ {n}\right)\right\rbrace$ are independent and identically distributed.

**Note (addendum).** Mathematical completion: Formally, on a probability space $(\Omega, ℱ, ℙ)$ with integer sample size $n \ge 1$, $(Y _ {i}, X _ {i}) : (\Omega, ℱ) \to (ℝ \times ℝ^{k}, ℬ(ℝ \times ℝ^{k}))$ ($i = 1, \dots, n$) satisfy $ℙ\bigl(\bigcap _ {i=1}^{n}\lbrace(Y _ {i}, X _ {i}) \in B _ {i}\rbrace\bigr) = \prod _ {i=1}^{n} P _ {Y,X}(B _ {i})$ for all Borel sets $B _ {1}, \dots, B _ {n} \in ℬ(ℝ \times ℝ^{k})$. Crucially for conditioning on the full $n \times k$ design matrix $𝑿 = (X _ {1}, \dots, X _ {n})'$ in `Theorem 4.1` and `Theorem 4.2`, mutual independence implies that conditional on $\sigma(𝑿) = \sigma(X _ {1}, \dots, X _ {n})$, the outcomes $Y _ {1}, \dots, Y _ {n}$ (and errors $e _ {1}, \dots, e _ {n}$) are conditionally mutually independent with $ℙ(Y _ {i} \in A \mid 𝑿) = ℙ(Y _ {i} \in A \mid X _ {i})$ almost surely for every $A \in ℬ(ℝ)$.

**Note.** Section 4.2 Random Sampling. Source passage: Ch_04/Ch_04.md, lines 16-16; manuscript p. 98.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L296-L304)

---

### Definition (4.2 clustered dependence)

**Depends on:** none

**Statement.**
A currently popular approach which allows for mutual dependence is known as **clustered dependence** which assumes that that observations are grouped into "clusters" (for example, schools). We will discuss clustering in more detail in Section 4.21.

**Note (addendum).** Mathematical completion: Formalizes a known finite partition $\lbrace1, \dots, n\rbrace = \bigsqcup _ {g=1}^{G} ℐ _ {g}$ into $G \ge 1$ non-empty disjoint index sets of sizes $n _ {g} = \vert ℐ _ {g}\vert \ge 1$ ($\sum _ {g=1}^{G} n _ {g} = n$) under which the cluster-level random arrays $\lbrace(𝒀 _ {g}, 𝑿 _ {g})\rbrace _ {g=1}^{G}$ are mutually independent across $g$ (`Assumption 4.4`) while permitting unrestricted joint dependence within each cluster $g$ (Hansen and Lee (2019, Section 2)).

**Note.** Section 4.21 introduces the formal cluster-independence assumption. Section 4.2 Random Sampling. Source passage: Ch_04/Ch_04.md, lines 23-23; manuscript p. 98-99.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

---

### Definition (4.3 intercept-only regression)

**Depends on:** Exercise 2.15

**Statement.**
We start with the simplest setting of the intercept-only model

$$
    \begin{aligned}
    Y & =\mu+e \cr
    𝔼[e] & =0 .
    \end{aligned}
$$

which is equivalent to the regression model with $k=1$ and $X=1$. In the intercept model $\mu=𝔼[Y]$ is the expectation of $Y$. (See Exercise 2.15.) The least squares estimator $\widehat{\mu}=\bar{Y}$ equals the sample mean as shown in equation (3.8).

**Referenced equations:**

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} 1 Y _ {i}}{\sum _ {i=1}^{n} 1^{2}}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}=\bar{Y}, \qquad (3.8)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the population decomposition $Y = \mu + e$ with $\mu = 𝔼[Y] \in ℝ$ and $𝔼[e] = 0$ requires $Y \in L^{1}(ℙ)$ ($𝔼\vert Y\vert \lt \infty$), while well-posedness of $\widehat{\mu} = \bar{Y} = n^{-1}\sum _ {i=1}^{n} Y _ {i}$ requires $n \ge 1$ (`hansen_2022_probabilitystatistics :: Definition 6.7`). Note that for $X \equiv 1$, the ${1 \times 1}$ design matrix $𝑿 = 𝟏 _ {n}$ deterministically satisfies $𝑿'𝑿 = n \gt 0$ for every $n \ge 1$.

**Note.** Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 27-36; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (4.3 sample mean expectation)

**Depends on:** Definition (4.3 intercept-only regression)

**Regime.** Common finite mean of the observations in the intercept-only regression.

**Delivers.** Unbiasedness of the sample mean.

**Statement.**
This shows that the expected value of the least squares estimator (the sample mean) equals the projection coefficient (the population expectation).

**Proof.**
We now calculate the expectation and variance of the estimator $\bar{Y}$. Since the sample mean is a linear function of the observations its expectation is simple to calculate

$$
    𝔼[\bar{Y}]=𝔼\left[\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[Y _ {i}\right]=\mu .
$$

**Note (addendum).** Mathematical completion: Exact `Mathlib` / `StatLean` hypotheses require $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in L^{1}(ℙ)$ ($𝔼\vert Y _ {i}\vert \lt \infty$) with common mean $𝔼[Y _ {i}] = \mu$ (`hansen_2022_probabilitystatistics :: Theorem 6.1`). Mutual independence (`Assumption 4.1`) is not needed for unbiasedness: by the triangle inequality $𝔼\vert\bar{Y}\vert \le n^{-1}\sum _ {i=1}^{n}𝔼\vert Y _ {i}\vert \lt \infty$, so $\bar{Y} \in L^{1}(ℙ)$ and finite-sum linearity of expectation gives $𝔼[\bar{Y}] = n^{-1}\sum _ {i=1}^{n}𝔼[Y _ {i}] = \mu$ under arbitrary dependence across $i$. Dropping $𝔼\vert Y _ {i}\vert \lt \infty$ falsifies the statement: if $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, then $\bar{Y} \sim \mathrm{Cauchy}(0, 1)$ and neither $\mu$ nor $𝔼[\bar{Y}]$ exists.

**Note.** The preceding display takes expectations term by term. Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 44-44; proof lines 38-42; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L308-L317)

---

### Definition 4.1

**Depends on:** none

**Statement.**
**Definition 4.1** An estimator $\widehat{\theta}$ for $\theta$ is **unbiased** if $𝔼[\widehat{\theta}]=\theta$.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 6.9`), given a statistical model $\lbrace P _ {\psi} : \psi \in \Psi\rbrace$ and parameter functional $\theta : \Psi \to ℝ^{m}$, a Borel-measurable statistic $\widehat{\theta}$ is unbiased for $\theta$ over $\Psi$ if and only if for **every** $\psi \in \Psi$, $𝔼 _ {\psi}\Vert\widehat{\theta}\Vert \lt \infty$ and $𝔼 _ {\psi}[\widehat{\theta}] = \theta(\psi)$ (universal quantification across $\Psi$ is essential: equality at a single parameter $\psi _ {0}$ holds trivially for the constant statistic $\widetilde{\theta} \equiv \theta(\psi _ {0})$ with zero variance). In conditional regression models (`Theorem 4.1`), conditional unbiasedness on $ℰ _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ means $𝔼 _ {\psi}[\Vert\widehat{\theta}\Vert \mid 𝑿] \lt \infty$ and $𝔼 _ {\psi}[\widehat{\theta} \mid 𝑿] = \theta(\psi)$ $P _ {\psi}$-almost surely on $ℰ _ {n}$ for all $\psi \in \Psi$.

**Note.** Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 47-47; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (4.3 sample mean variance)

**Depends on:** Assumption 4.1, Definition (4.3 intercept-only regression)

**Regime.** i.i.d. observations with common variance in the intercept-only model; inherited: Assumption 4.1.

**Delivers.** Variance of the sample mean equals the population variance divided by sample size.

**Statement.**
We have shown that $\mathop{\mathrm{var}}\nolimits[\bar{Y}]=\frac{1}{n} \sigma^{2}$. This is the familiar formula for the variance of the sample mean.

**Proof.**
We next calculate the variance of the estimator $\bar{Y}$ under Assumption 4.1. Making the substitution $Y _ {i}=\mu+e _ {i}$ we find

$$
    \bar{Y}-\mu=\frac{1}{n} \sum _ {i=1}^{n} e _ {i} .
$$

Then

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\bar{Y}] & =𝔼\left[(\bar{Y}-\mu)^{2}\right] \cr
    & =𝔼\left[\left(\frac{1}{n} \sum _ {i=1}^{n} e _ {i}\right)\left(\frac{1}{n} \sum _ {j=1}^{n} e _ {j}\right)\right] \cr
    & =\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} 𝔼\left[e _ {i} e _ {j}\right] \cr
    & =\frac{1}{n^{2}} \sum _ {i=1}^{n} \sigma^{2} \cr
    & =\frac{1}{n} \sigma^{2} .
    \end{aligned}
$$

The second-to-last inequality is because $𝔼\left[e _ {i} e _ {j}\right]=\sigma^{2}$ for $i=j$ yet $𝔼\left[e _ {i} e _ {j}\right]=0$ for $i \neq j$ due to independence.

**Note (printed slip).** The sentence after the variance calculation refers to “the second-to-last inequality”. The display contains only equalities; the step meant is the second-to-last equality, where the double sum of E[e_i e_j] reduces to the single sum of σ².

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in L^{2}(ℙ)$ ($𝔼[Y _ {i}^{2}] \lt \infty$, so $\mu = 𝔼[Y _ {i}] \in ℝ$, $\sigma^{2} := 𝔼[e _ {i}^{2}] = \mathop{\mathrm{var}}\nolimits[Y _ {i}] \lt \infty$, and $\vert e _ {i}e _ {j}\vert \le \frac{1}{2}(e _ {i}^{2} + e _ {j}^{2}) \in L^{1}(ℙ){}$) with pairwise uncorrelated centered errors $𝔼[e _ {i}e _ {j}] = 0$ for all $i \ne j$ (`hansen_2022_probabilitystatistics :: Theorem 6.3`). Under `Assumption 4.1`, mutual independence of $Y _ {i}$ and $Y _ {j}$ ($i \ne j$) implies independence of $e _ {i} = Y _ {i} - \mu$ and $e _ {j} = Y _ {j} - \mu$, whence $𝔼[e _ {i}e _ {j}] = 𝔼[e _ {i}]𝔼[e _ {j}] = 0 \cdot 0 = 0$. Neither hypothesis can be dropped: if $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} t _ {2}$ ($𝔼[Y _ {i}] = 0$ but $𝔼[Y _ {i}^{2}] = +\infty$), then $\mathop{\mathrm{var}}\nolimits[\bar{Y}] = +\infty$; if $Y _ {1} = \dots = Y _ {n}$ with $\sigma^{2} \gt 0$ ($n \ge 2$), then $\mathop{\mathrm{var}}\nolimits[\bar{Y}] = \sigma^{2} \ne \sigma^{2}/n$.

**Note.** The calculation before the concluding paragraph expands the centered mean into a double sum. Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 69-69; proof lines 49-67; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L319-L333). Also: [`result_4_3_sample_mean_variance_uncorrelated`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L335-L349)

---

### Assumption 4.2

**Depends on:** none

**Regime.** Linear conditional mean, finite second moments of response and regressors, positive definite population design matrix.

**Statement.**
**Assumption 4.2 Linear Regression Model**
The variables ( $Y, X$ ) satisfy the linear regression equation

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (4.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (4.2)
    \end{aligned}
$$

The variables have finite second moments

$$
    \begin{aligned}
    & 𝔼\left[Y^{2}\right]\lt\infty, \cr
    & 𝔼\Vert X\Vert^{2}\lt\infty,
    \end{aligned}
$$

and an invertible design matrix

$$
    𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]\gt0 .
$$

**Note (addendum).** Mathematical completion: Distinguish the **linear CEF** restriction $𝔼[e \mid X] = 0$ a.s. in (4.2) (equivalently $𝔼[Y \mid X] = X'\beta$ $P _ {X}$-almost surely) from the weaker **population linear projection** condition $𝔼[X e] = 𝟎$ of Chapter 3 (`Definition (3.2 population linear projection)`): under $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$, Cauchy–Schwarz ensures $XY \in L^{1}(ℙ)$ and $𝔼[e^{2}] \le 2𝔼[Y^{2}] + 2\Vert\beta\Vert^{2}𝔼\Vert X\Vert^{2} \lt \infty$, while `Theorem 2.1` gives $𝔼[Xe] = 𝔼[X𝔼[e \mid X]] = 𝟎$, so $𝑸 _ {XX} = 𝔼[XX'] \gt 0$ (`Matrix.PosDef` in `Mathlib`) uniquely identifies $\beta = 𝑸 _ {XX}^{-1}𝔼[XY]$. However, population positive definiteness $𝑸 _ {XX} \gt 0$ does **not** guarantee sample invertibility $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ at finite $n$ (`Example (4.7 single dummy regressor)`): every finite-sample result using $(𝑿'𝑿)^{-1}$ additionally requires conditioning on the $\sigma(𝑿)$-measurable full-rank event $ℰ _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace = \lbrace\det(𝑿'𝑿) \gt 0\rbrace$ (with $ℙ(ℰ _ {n}) \gt 0$, and $ℙ(ℰ _ {n}) = 1$ when stated for all realizations a.s.).

**Note.** Section 4.4 Linear Regression Model. Source passage: Ch_04/Ch_04.md, lines 75-103; manuscript p. 100.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L353-L365)

---

### Assumption 4.3

**Depends on:** Assumption 4.2

**Regime.** Constant conditional error variance; inherited: Assumption 4.2.

**Statement.**
**Assumption 4.3 Homoskedastic Linear Regression Model**
In addition to Assumption 4.2

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2}(X)=\sigma^{2} \qquad (4.3)
$$

is independent of $X$.

**Note (addendum).** Mathematical completion: Under `Assumption 4.2`, $e^{2} \in L^{1}(ℙ)$ ensures the conditional variance $\sigma^{2}(X) := 𝔼[e^{2} \mid X] \ge 0$ exists almost surely as a $\sigma(X)$-measurable random variable, and (4.3) requires $\sigma^{2}(X) = \sigma^{2}$ $P _ {X}$-almost surely for a deterministic constant $\sigma^{2} = 𝔼[e^{2}] \in [0, \infty)$ (with strict positivity $\sigma^{2} \gt 0$ needed whenever dividing by $\sigma^{2}$ as in `Theorem 4.4`). Note that $𝔼[e \mid X] = 0$ together with $𝔼[e^{2} \mid X] = \sigma^{2}$ is still strictly weaker than full independence $e \perp X$: if $X \sim \mathrm{Uniform}\lbrace-1, 1\rbrace$, $Z \sim \mathrm{N}(0, 1) \perp X$, $W \sim \chi _ {1}^{2} \perp X$, and $e = Z$ when $X = -1$ while $e = (W - 1)/\sqrt{2}$ when $X = 1$, then $𝔼[e \mid X] = 0$ and $𝔼[e^{2} \mid X] = 1$, yet $𝔼[e^{3} \mid X = 1] = 𝔼[(W - 1)^{3}]/2^{3/2} = 2\sqrt{2} \ne 0 = 𝔼[e^{3} \mid X = -1]$.

**Note.** Section 4.4 Linear Regression Model. Source passage: Ch_04/Ch_04.md, lines 107-114; manuscript p. 100.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L367-L375)

---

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

---

### Theorem 4.1

**Depends on:** Assumption 4.1, Assumption 4.2, Result (4.5 OLS error decomposition), Theorem 2.3

**Regime.** i.i.d. linear regression with finite second moments and a sample Gram matrix of full rank almost surely; inherited: Assumption 4.1 and Assumption 4.2.

**Delivers.** Unbiasedness of OLS conditional on the regressor matrix.

**Statement.**
**Theorem 4.1 Expectation of Least Squares Estimator**
In the linear regression model (Assumption 4.2) with i.i.d. sampling (Assumption 4.1)

$$
    𝔼[\widehat{\beta} \mid 𝑿]=\beta . \qquad (4.7)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (4.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (4.2)
    \end{aligned}
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

**Proof.**
First take summation notation. Observe that under (4.1)-(4.2)

$$
    𝔼\left[Y _ {i} \mid X _ {1}, \ldots, X _ {n}\right]=𝔼\left[Y _ {i} \mid X _ {i}\right]=X _ {i}^{\prime} \beta . \qquad (4.4)
$$

The first equality states that the conditional expectation of $Y _ {i}$ given $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ only depends on $X _ {i}$ because the observations are independent across $i$. The second equality is the assumption of a linear conditional expectation.

Using definition (3.11), the conditioning theorem (Theorem 2.3), the linearity of expectations, (4.4), and properties of the matrix inverse,

$$
    \begin{aligned}
    𝔼\left[\widehat{\beta} \mid X _ {1}, \ldots, X _ {n}\right] & =𝔼\left[\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \mid X _ {1}, \ldots, X _ {n}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} 𝔼\left[\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \mid X _ {1}, \ldots, X _ {n}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} \sum _ {i=1}^{n} 𝔼\left[X _ {i} Y _ {i} \mid X _ {1}, \ldots, X _ {n}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} \sum _ {i=1}^{n} X _ {i} 𝔼\left[Y _ {i} \mid X _ {i}\right] \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \beta \cr
    & =\beta .
    \end{aligned}
$$

Now let's show the same result using matrix notation. (4.4) implies

$$
    𝔼[𝒀 \mid 𝑿]=\left(\begin{array}{c}
    \vdots \cr
    𝔼\left[Y _ {i} \mid 𝑿\right] \cr
    \vdots
    \end{array}\right)=\left(\begin{array}{c}
    \vdots \cr
    X _ {i}^{\prime} \beta \cr
    \vdots
    \end{array}\right)=𝑿 \beta . \qquad (4.5)
$$

Similarly

$$
    𝔼[𝒆 \mid 𝑿]=\left(\begin{array}{c}
    \vdots \cr
    𝔼\left[e _ {i} \mid 𝑿\right] \cr
    \vdots
    \end{array}\right)=\left(\begin{array}{c}
    \vdots \cr
    𝔼\left[e _ {i} \mid X _ {i}\right] \cr
    \vdots
    \end{array}\right)=0 .
$$

Using $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$, the conditioning theorem, the linearity of expectations, (4.5), and the properties of the matrix inverse,

$$
    \begin{aligned}
    𝔼[\widehat{\beta} \mid 𝑿] & =𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀 \mid 𝑿\right] \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝔼[𝒀 \mid 𝑿] \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \beta \cr
    & =\beta .
    \end{aligned}
$$

At the risk of belaboring the derivation, another way to calculate the same result is as follows. Insert $𝒀=𝑿 \beta+𝒆$ into the formula for $\widehat{\beta}$ to obtain

$$
    \begin{aligned}
    \widehat{\beta} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime}(𝑿 \beta+𝒆)\right) \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \beta+\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒆\right) \cr
    & =\beta+\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆 . \qquad (4.6)
    \end{aligned}
$$

This is a useful linear decomposition of the estimator $\widehat{\beta}$ into the true parameter $\beta$ and the stochastic component $\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆$.
Once again, we can calculate that

$$
    \begin{aligned}
    𝔼[\widehat{\beta}-\beta \mid 𝑿] & =𝔼\left[\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆 \mid 𝑿\right] \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝔼[𝒆 \mid 𝑿]=0 .
    \end{aligned}
$$

Regardless of the method we have shown that $𝔼[\widehat{\beta} \mid 𝑿]=\beta$. We have shown the following theorem.

**Note (addendum).** Mathematical completion (strict exogeneity, full-rank conditioning, and complete measure-theoretic proof): Exact `Mathlib` / `StatLean` hypotheses require $n \ge k \ge 1$, $𝔼\vert e _ {i}\vert \lt \infty$ (implied by `Assumption 4.2`), **strict exogeneity** $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. (conditioning on the *entire* $n \times k$ design matrix $𝑿 = (X _ {1}, \dots, X _ {n})'$), and restriction to the $\sigma(𝑿)$-measurable full-rank event $ℰ _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (implicitly assumed to satisfy $ℙ(ℰ _ {n}) = 1$ at line 211; when $0 \lt ℙ(ℰ _ {n}) \lt 1$ as in `Example (4.7 single dummy regressor)`, $𝔼[\widehat{\beta}\mathbb{1} _ {ℰ _ {n}} \mid 𝑿] = \beta\mathbb{1} _ {ℰ _ {n}}$ a.s. and $𝔼[\widehat{\beta} \mid ℰ _ {n}] = \beta$, whereas unconditional $𝔼[\widehat{\beta}]$ does not exist—and even when $ℙ(ℰ _ {n}) = 1$ under Gaussian regressors, unconditional $𝔼\Vert\widehat{\beta}\Vert = +\infty$ at $n = k$ by `Theorem 4.3` / `Theorem 5.5`). *Why i.i.d. sampling converts individual CEF into strict exogeneity*: Under `Assumption 4.1` and (4.2), for any Borel sets $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{k})$, mutual independence of $(e _ {1}, X _ {1}), \dots, (e _ {n}, X _ {n})$ gives $𝔼\bigl[e _ {i}\prod _ {j=1}^{n}\mathbb{1} _ {B _ {j}}(X _ {j})\bigr] = 𝔼[e _ {i}\mathbb{1} _ {B _ {i}}(X _ {i})]\prod _ {j \ne i}ℙ(X _ {j} \in B _ {j}) = 𝔼[𝔼[e _ {i} \mid X _ {i}]\mathbb{1} _ {B _ {i}}(X _ {i})]\prod _ {j \ne i}ℙ(X _ {j} \in B _ {j}) = 0$; since measurable rectangles form a $\pi$-system generating $\sigma(𝑿)$, Dynkin's $\pi\text{-}\lambda$ theorem yields $𝔼[e _ {i} \mid 𝑿] = 0$ a.s. for all $i = 1, \dots, n$. On $ℰ _ {n}$, $(𝑿'𝑿)^{-1}𝑿'$ is $\sigma(𝑿)$-measurable and finite while $𝔼[\Vert 𝒆\Vert \mid 𝑿] \lt \infty$ a.s., so `Theorem 2.3` justifies $𝔼[\widehat{\beta} - \beta \mid 𝑿] = (𝑿'𝑿)^{-1}𝑿'𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s. *Two sharp counterexamples when hypotheses are weakened*: (1) Under **time-series or spatial dependence**, contemporaneous $𝔼[e _ {i} \mid X _ {i}] = 0$ does **not** imply $𝔼[e _ {i} \mid 𝑿] = 0$: in a stationary Gaussian AR(1) $Y _ {i} = \beta Y _ {i-1} + e _ {i}$ (${\vert\beta\vert \lt 1}$, $X _ {i} = Y _ {i-1}$, $e _ {i} \perp (Y _ {i-1}, Y _ {i-2}, \dots){}$), $𝔼[e _ {i} \mid X _ {i}] = 0$ holds, yet $X _ {i+1} = \beta X _ {i} + e _ {i}$ depends on $e _ {i}$ so $𝔼[e _ {i} \mid 𝑿] \ne 0$ and OLS is biased in finite samples; (2) under mere **linear projection** $Y = X'\beta + e$ with $𝔼[X e] = 𝟎$ (`Definition (3.2 population linear projection)` without $𝔼[e \mid X] = 0$), taking $X \sim \mathrm{N}(0, 1)$ and $Y = X^{3}$ gives projection slope $\beta = 𝔼[X^{4}]/𝔼[X^{2}] = 3$ and $e = X^{3} - 3X$, yet $𝔼[\widehat{\beta} \mid 𝑿] = (\sum _ {i=1}^{n}X _ {i}^{4})/(\sum _ {i=1}^{n}X _ {i}^{2}) \ne 3$ a.s.

**Note.** Section 4.5 gives three calculations before the boxed theorem. The third calculation uses and derives the OLS error decomposition. Section 4.5 Expectation of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 202-207; proof lines 120-200; manuscript p. 102.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L511-L658). Also: [`theorem_4_1_random_design_strictExog`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L660-L738), [`theorem_4_1`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L432-L458)

---

### Definition (4.6 conditional covariance matrix)

**Depends on:** none

**Statement.**
For any $r \times 1$ random vector $Z$ define the $r \times r$ covariance matrix

$$
    \mathop{\mathrm{var}}\nolimits[Z]=𝔼\left[(Z-𝔼[Z])(Z-𝔼[Z])^{\prime}\right]=𝔼\left[Z Z^{\prime}\right]-(𝔼[Z])(𝔼[Z])^{\prime}
$$

and for any pair $(Z, X)$ define the conditional covariance matrix

$$
    \mathop{\mathrm{var}}\nolimits[Z \mid X]=𝔼\left[(Z-𝔼[Z \mid X])(Z-𝔼[Z \mid X])^{\prime} \mid X\right] .
$$

We define $𝑽 _ {\widehat{\beta}} \stackrel{\text { def }}{=} \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ as the conditional covariance matrix of the regression coefficient estimators.

**Note (addendum).** Mathematical completion: Finiteness of $\mathop{\mathrm{var}}\nolimits[Z] \in ℝ^{r \times r}$ requires $𝔼\Vert Z\Vert^{2} \lt \infty$ (`MemLp Z 2`), whereas existence of an a.s.-finite $\sigma(X)$-measurable matrix $\mathop{\mathrm{var}}\nolimits[Z \mid X]$ requires only conditional square-integrability $𝔼[\Vert Z\Vert^{2} \mid X] \lt \infty$ a.s. (guaranteed by Tonelli's theorem when $𝔼\Vert Z\Vert^{2} \lt \infty$, and holding for $\widehat{\beta}$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ whenever $𝔼[\Vert 𝒆\Vert^{2} \mid 𝑿] \lt \infty$ a.s.—even when unconditional $𝔼\Vert\widehat{\beta}\Vert^{2} = +\infty$ as in `Theorem 4.3` for $n - k \le 1$). For every $\sigma(X)$-measurable vector $c \in ℝ^{r}$, $c'\mathop{\mathrm{var}}\nolimits[Z \mid X]c = 𝔼[(c'(Z - 𝔼[Z \mid X]))^{2} \mid X] \ge 0$ a.s., so $\mathop{\mathrm{var}}\nolimits[Z \mid X]$ is almost surely symmetric positive semidefinite.

**Note.** Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 217-229; manuscript p. 102.

---

### Result (4.6 conditional error covariance matrix)

**Depends on:** Assumption 4.1, Assumption 4.2, Definition (4.6 conditional covariance matrix)

**Regime.** i.i.d. observations with zero conditional error mean and finite second moments; inherited: Assumption 4.1 and Assumption 4.2.

**Delivers.** Diagonal conditional covariance matrix for the stacked errors.

**Statement.**
Thus $𝑫$ is a diagonal matrix with $i^{t h}$ diagonal element $\sigma _ {i}^{2}$ :

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

**Referenced equations:**

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (4.2)
    \end{aligned}
$$

**Proof.**
The conditional covariance matrix of the $n \times 1$ regression error $𝒆$ is the $n \times n$ matrix

$$
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]=𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right] \stackrel{\text { def }}{=} 𝑫 .
$$

The $i^{t h}$ diagonal element of $𝑫$ is

$$
    𝔼\left[e _ {i}^{2} \mid 𝑿\right]=𝔼\left[e _ {i}^{2} \mid X _ {i}\right]=\sigma _ {i}^{2}
$$

while the $i j^{t h}$ off-diagonal element of $𝑫$ is

$$
    𝔼\left[e _ {i} e _ {j} \mid 𝑿\right]=𝔼\left(e _ {i} \mid X _ {i}\right) 𝔼\left[e _ {j} \mid X _ {j}\right]=0
$$

where the first equality uses independence of the observations (Assumption 4.1) and the second is (4.2).

**Note (addendum).** Mathematical completion: Requires $n \ge 1$, `Assumption 4.1`, and `Assumption 4.2` ($𝔼[e _ {i} \mid X _ {i}] = 0$ a.s. and $𝔼[e _ {i}^{2}] \lt \infty$, so $\sigma _ {i}^{2} := \sigma^{2}(X _ {i}) = 𝔼[e _ {i}^{2} \mid X _ {i}] \in [0, \infty)$ a.s.). Formally, for every measurable rectangle $R = \prod _ {m=1}^{n} B _ {m}$ ($B _ {m} \in ℬ(ℝ^{k}){}$), mutual independence of $(e _ {m}, X _ {m}) _ {m=1}^{n}$ gives $𝔼[e _ {i}^{2}\mathbb{1} _ {R}(𝑿)] = 𝔼[e _ {i}^{2}\mathbb{1} _ {B _ {i}}(X _ {i})]\prod _ {m \ne i}ℙ(X _ {m} \in B _ {m}) = 𝔼[\sigma^{2}(X _ {i})\mathbb{1} _ {R}(𝑿)]$ and, for $i \ne j$ (with $𝔼\vert e _ {i}e _ {j}\vert = (𝔼\vert e _ {i}\vert)^{2} \lt \infty$), $𝔼[e _ {i}e _ {j}\mathbb{1} _ {R}(𝑿)] = 𝔼[e _ {i}\mathbb{1} _ {B _ {i}}(X _ {i})]𝔼[e _ {j}\mathbb{1} _ {B _ {j}}(X _ {j})]\prod _ {m \notin \lbrace i,j\rbrace}ℙ(X _ {m} \in B _ {m}) = 0$, so Dynkin's $\pi\text{-}\lambda$ theorem yields $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2}$ a.s. and $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ a.s. Dropping `Assumption 4.1` allows non-diagonal $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]$ even when $𝔼[𝒆 \mid 𝑿] = 𝟎$ (`Result (4.21 conditional variance of clustered OLS)`).

**Note.** Immediately before the matrix display the book calculates the diagonal and off-diagonal elements. Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 251-260; proof lines 232-250; manuscript p. 102.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L742-L809)

---

### Result (4.6 covariance under a linear transformation)

**Depends on:** Assumption 4.2, Result (4.6 conditional error covariance matrix)

**Regime.** A matrix determined by the regressors, with conditional error covariance as in (4.8).

**Delivers.** Conditional covariance of a linear transformation of the response.

**Statement.**
For any $n \times r$ matrix $𝑨=𝑨(𝑿)$,

$$
    \mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒆 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨 . \qquad (4.9)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (4.9)): Assume $𝒀 = 𝑿\beta + 𝒆$ with $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆' \mid 𝑿] = 𝑫$ a.s. satisfying $𝔼[\Vert 𝒆\Vert^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑫) \lt \infty$ a.s., and let $𝑨 = 𝑨(𝑿) : \Omega \to ℝ^{n \times r}$ be any $\sigma(𝑿)$-measurable matrix that is a.s. finite on the conditioning event ($\sigma(𝑿)$-measurability is indispensable: if $n = r = 1$, $e \sim \mathrm{N}(0, 1) \perp X$, $\beta = 0$, and $A = e$, then $\mathop{\mathrm{var}}\nolimits[A'Y \mid X] = \mathop{\mathrm{var}}\nolimits[e^{2}] = 2 \ne e^{2} = A'DA$). By `Theorem 2.3`, $𝔼[𝑨'𝒀 \mid 𝑿] = 𝑨'(𝑿\beta + 𝔼[𝒆 \mid 𝑿]) = 𝑨'𝑿\beta$ a.s. and $𝔼[𝑨'𝒆 \mid 𝑿] = 𝑨'𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., so $𝑨'𝒀 - 𝔼[𝑨'𝒀 \mid 𝑿] = 𝑨'𝒆 = 𝑨'𝒆 - 𝔼[𝑨'𝒆 \mid 𝑿]$ a.s., establishing $\mathop{\mathrm{var}}\nolimits[𝑨'𝒀 \mid 𝑿] = \mathop{\mathrm{var}}\nolimits[𝑨'𝒆 \mid 𝑿]$. Next, $\Vert 𝑨'𝒆\Vert^{2} \le \Vert 𝑨\Vert _ {\mathrm{op}}^{2}\Vert 𝒆\Vert^{2}$ gives $𝔼[\Vert 𝑨'𝒆\Vert^{2} \mid 𝑿] \le \Vert 𝑨\Vert _ {\mathrm{op}}^{2}\mathop{\mathrm{tr}}\nolimits(𝑫) \lt \infty$ a.s., so pulling out the $\sigma(𝑿)$-measurable matrices $𝑨'$ and $𝑨$ entrywise via `Theorem 2.3` yields $\mathop{\mathrm{var}}\nolimits[𝑨'𝒆 \mid 𝑿] = 𝔼[𝑨'𝒆(𝑨'𝒆)' \mid 𝑿] = 𝔼[𝑨'𝒆𝒆'𝑨 \mid 𝑿] = 𝑨'𝔼[𝒆𝒆' \mid 𝑿]𝑨 = 𝑨'𝑫𝑨$ a.s.

**Note.** Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 264-268; manuscript p. 103.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L813-L836)

---

### Theorem 4.2

**Depends on:** Assumption 4.1, Assumption 4.2, Assumption 4.3, Result (4.6 conditional error covariance matrix), Result (4.6 covariance under a linear transformation)

**Regime.** i.i.d. linear regression with an invertible sample Gram matrix; inherited: Assumption 4.1 and Assumption 4.2, plus Assumption 4.3 for the homoskedastic case.

**Delivers.** Conditional covariance matrix of OLS under heteroskedasticity and its homoskedastic simplification.

**Statement.**
**Theorem 4.2 Variance of Least Squares Estimator**
In the linear regression model (Assumption 4.2) with i.i.d. sampling (Assumption 4.1)

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.10)
$$

where $𝑫$ is defined in (4.8). If in addition the error is homoskedastic (Assumption 4.3) then (4.10) simplifies to $𝑽 _ {\widehat{\beta}}=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}$.

**Referenced equations:**

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2}(X)=\sigma^{2} \qquad (4.3)
$$

**Proof.**
In the special case of the linear homoskedastic regression model (4.3), then $𝔼\left[e _ {i}^{2} \mid X _ {i}\right]=\sigma _ {i}^{2}=\sigma^{2}$ and we have the simplification $𝑫=𝑰 _ {n} \sigma^{2}$. In general, however, $𝑫$ need not necessarily take this simplified form.

For any $n \times r$ matrix $𝑨=𝑨(𝑿)$,

$$
    \mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒆 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨 . \qquad (4.9)
$$

In particular, we can write $\widehat{\beta}=𝑨^{\prime} 𝒀$ where $𝑨=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}$ and thus

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=𝑨^{\prime} 𝑫 𝑨=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑫 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

It is useful to note that

$$
    𝑿^{\prime} 𝑫 𝑿=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \sigma _ {i}^{2},
$$

a weighted version of $𝑿^{\prime} 𝑿$.

In the special case of the linear homoskedastic regression model, $𝑫=𝑰 _ {n} \sigma^{2}$, so $𝑿^{\prime} 𝑫 𝑿=𝑿^{\prime} 𝑿 \sigma^{2}$, and the covariance matrix simplifies to $𝑽 _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}$.

**Note (addendum).** Mathematical completion: Exact hypotheses require $n \ge k \ge 1$, `Assumption 4.1`, and `Assumption 4.2` (giving $𝔼[\Vert 𝒆\Vert^{2} \mid 𝑿] = \sum _ {i=1}^{n}\sigma _ {i}^{2} \lt \infty$ a.s.), evaluated on the $\sigma(𝑿)$-measurable full-rank event $ℰ _ {n} = \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (implicitly $ℙ(ℰ _ {n}) = 1$; if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, $(𝑿'𝑿)^{-1}$ is undefined). On $ℰ _ {n}$, $𝑨(𝑿) = 𝑿(𝑿'𝑿)^{-1}$ is $\sigma(𝑿)$-measurable and finite, so `Result (4.6 covariance under a linear transformation)` yields (4.10); by item 1 of `Theorem A.4`, $𝑽 _ {\widehat{\beta}} \ge 𝟎$ a.s., and $𝑽 _ {\widehat{\beta}} \gt 𝟎$ whenever $\mathop{\mathrm{rank}}\nolimits(𝑫^{1/2}𝑿) = k$ (in particular whenever $\min _ {1 \le i \le n}\sigma _ {i}^{2} \gt 0$ on $ℰ _ {n}$). Note that in a mere population linear projection ($𝔼[X e] = 𝟎$ without $𝔼[e \mid X] = 0$), $\sigma _ {i}^{2} = 𝔼[e _ {i}^{2} \mid X _ {i}]$ must be replaced in $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ by $\mathop{\mathrm{var}}\nolimits[e _ {i} \mid X _ {i}] = \sigma _ {i}^{2} - (𝔼[e _ {i} \mid X _ {i}])^{2}$, while the conditional MSE matrix $𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)' \mid 𝑿]$ acquires the extra conditional bias outer product $(𝑿'𝑿)^{-1}𝑿'𝔼[𝒆 \mid 𝑿]𝔼[𝒆 \mid 𝑿]'𝑿(𝑿'𝑿)^{-1}$.

**Note.** Section 4.6 evaluates the covariance of a linear transformation at the OLS coefficient matrix. The displayed transformation rule is also recorded individually. Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 286-293; proof lines 262-284; manuscript p. 103.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L879-L995). Also: [`theorem_4_2`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L840-L877)

---

[Next part](part_02.md)
