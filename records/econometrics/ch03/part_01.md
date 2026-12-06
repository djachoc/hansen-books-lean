[Econometrics: records](../README.md) / [`ch03`](../ch03.md) / part 1 of 4

### Definition (3.2 population linear projection)

**Depends on:** none

**Statement.**
In Section 2.18 we derived and discussed the best linear predictor of $Y$ given $X$ for a pair of random variables $(Y, X) \in ℝ \times ℝ^{k}$ and called this the linear projection model. We are now interested in estimating the parameters of this model, in particular the projection coefficient

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (3.1)
$$

The linear projection model applies to the random variables $(Y, X)$. This is the probability model described in Section 2.18. The model is

$$
    Y=X^{\prime} \beta+e \qquad (3.2)
$$

where the linear projection coefficient $\beta$ is defined as

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b), \qquad (3.3)
$$

the minimizer of the expected squared error

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] . \qquad (3.4)
$$

The coefficient has the explicit solution (3.1).

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, well-posedness of $S(b) = 𝔼[(Y - X^{\prime}b)^{2}] \lt \infty$ for all $b \in ℝ^{k}$ and existence and uniqueness of the population minimizer $\beta = (𝔼[XX^{\prime}])^{-1}𝔼[XY]$ in (3.1)–(3.4) require $(Y, X) : \Omega \to ℝ \times ℝ^{k}$ to be Borel measurable with finite second moments $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert _ {2}^{2} \lt \infty$ (`MemLp` of order ${2}$ in `Mathlib`) and positive definite regressor second-moment matrix $𝔼[XX^{\prime}] \gt 0$ (`Assumption 2.1` and `Theorem 2.9`); if $𝔼[XX^{\prime}] \ge 0$ is singular ($\det 𝔼[XX^{\prime}] = 0$), $\mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} S(b) = \lbrace b \in ℝ^{k} : 𝔼[XX^{\prime}]b = 𝔼[XY]\rbrace$ is an infinite affine subspace although the best linear predictor $X^{\prime}b$ remains $ℙ$-a.s. unique.

**Note.** The population model and coefficient are recalled from Section 2.18. Section 3.2 Samples. Source passage: Ch_03/Ch_03.md, lines 11-15, 32-50; manuscript p. 61-62.

---

### Definition (3.2 dataset and sample)

**Depends on:** none

**Statement.**
Notationally we wish to distinguish observations (realizations) from the underlying random variables. The random variables are $(Y, X)$. The observations are $\left(Y _ {i}, X _ {i}\right)$. From the vantage of the researcher the latter are numbers. From the vantage of statistical theory we view them as realizations of random variables. For individual observations we append a subscript $i$ which runs from 1 to $n$, thus the $i^{t h}$ observation is ( $Y _ {i}, X _ {i}$ ). The number $n$ is the sample size. The **dataset** or **sample** is $\left\lbrace\left(Y _ {i}, X _ {i}\right): i=1, \ldots, n\right\rbrace$.

From the viewpoint of empirical analysis a dataset is an array of numbers. It is typically organized as a table where each column is a variable and each row is an observation. For empirical analysis the dataset is fixed in the sense that they are numbers presented to the researcher. For statistical analysis we view the dataset as random, or more precisely as a realization of a random process.

**Note.** Section 3.2 Samples. Source passage: Ch_03/Ch_03.md, lines 20-22; manuscript p. 61.

---

### Assumption 3.1

**Depends on:** Definition (3.2 dataset and sample)

**Regime.** Identically distributed observations from a common distribution F.

**Statement.**
**Assumption 3.1** The variables $\left\lbrace\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {i}, X _ {i}\right), \ldots,\left(Y _ {n}, X _ {n}\right)\right\rbrace$ are **identically distributed**; they are draws from a common distribution $F$.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {i}, X _ {i}) : (\Omega, ℱ, ℙ) \to ℝ \times ℝ^{k}$ ($1 \le i \le n$) are Borel-measurable random vectors sharing a common marginal Borel law $P _ {(Y _ {i}, X _ {i})} = F$ on $ℝ \times ℝ^{k}$. Note that `Assumption 3.1` imposes identical marginal distributions without requiring independence across $i$ (thus accommodating i.i.d. sampling, strictly stationary time series, and identically distributed cluster draws), while well-posedness of the common projection parameter $\beta = (\int xx^{\prime}\thinspace dF(y, x))^{-1}\int xy\thinspace dF(y, x)$ additionally requires $\int (y^{2} + \Vert x\Vert _ {2}^{2})\thinspace dF(y, x) \lt \infty$ and $\int xx^{\prime}\thinspace dF(y, x) \gt 0$ (`Assumption 2.1`).

**Note.** Section 3.2 Samples. Source passage: Ch_03/Ch_03.md, lines 26-26; manuscript p. 61.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L130-L136)

---

### Definition (3.2 population and data-generating process)

**Depends on:** Definition (3.2 dataset and sample), Assumption 3.1

**Statement.**
In econometric theory we refer to the underlying common distribution $F$ as the **population**. Some authors prefer the label **data-generating-process** (DGP). You can think of it as a theoretical concept or an infinitely-large potential population. In contrast, we refer to the observations available to us $\left\lbrace\left(Y _ {i}, X _ {i}\right)\right.$ : $i=1, \ldots, n\rbrace$ as the **sample** or **dataset**. In some contexts the dataset consists of all potential observations, for example administrative tax records may contain every single taxpayer in a political unit. Even in this case we can view the observations as if they are random draws from an underlying infinitely-large population as this will allow us to apply the tools of statistical theory.

**Note.** Section 3.2 Samples. Source passage: Ch_03/Ch_03.md, lines 30-30; manuscript p. 62.

---

### Definition (3.3 sample mean)

**Depends on:** Definition (3.2 dataset and sample)

**Statement.**
To start, suppose that we are interested in the population mean $\mu$ of a random variable $Y$ with distribution function $F$

$$
    \mu=𝔼[Y]=\int _ {-\infty}^{\infty} y d F(y). \qquad (3.5)
$$

The expectation $\mu$ is a function of the distribution $F$. To estimate $\mu$ given $n$ random variables $Y _ {i}$ from $F$ a natural estimator is the sample mean

$$
    \widehat{\mu}=\bar{Y}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i} .
$$

Notice that we have written this using two pieces of notation. The notation $\bar{Y}$ with the bar on top is conventional for a sample mean. The notation $\widehat{\mu}$ with the hat " $\wedge$ " is conventional in econometrics to denote an estimator of the parameter $\mu$. In this case $\bar{Y}$ is the estimator of $\mu$, so $\widehat{\mu}$ and $\bar{Y}$ are the same. The sample mean $\bar{Y}$ can be viewed as the natural analog of the population mean (3.5) because $\bar{Y}$ equals the expectation (3.5) with respect to the empirical distribution – the discrete distribution which puts weight ${1} / n$ on each observation $Y _ {i}$. There are other justifications for $\bar{Y}$ as an estimator for $\mu$. We will defer these discussions for now. Suffice it to say that it is the conventional estimator.

**Note (addendum).** Mathematical completion: Well-posedness of the population expectation $\mu = 𝔼[Y] = \int _ {-\infty}^{\infty} y\thinspace dF(y)$ in (3.5) as a finite real Lebesgue–Stieltjes integral requires integrability $𝔼\vert Y\vert = \int _ {-\infty}^{\infty} \vert y\vert\thinspace dF(y) \lt \infty$ (`Integrable` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Definition (2.26 well-defined expectation)`), whereas for any integer $n \ge 1$ and Borel-measurable $Y _ {1}, \dots, Y _ {n} : \Omega \to ℝ$, the sample mean $\bar{Y} = n^{-1}\sum _ {i=1}^{n} Y _ {i} = \int _ {-\infty}^{\infty} y\thinspace d\widehat{F} _ {n}(y)$—the exact expectation under the random empirical probability measure $\widehat{F} _ {n} := n^{-1}\sum _ {i=1}^{n} \delta _ {Y _ {i}}$—is a well-defined Borel-measurable random variable even when $𝔼\vert Y\vert$ fails to exist (e.g., Cauchy $F$), and satisfies $𝔼[\bar{Y}] = \mu$ whenever $𝔼\vert Y _ {i}\vert \lt \infty$ and $𝔼[Y _ {i}] = \mu$ for $1 \le i \le n$.

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 56-68; manuscript p. 62.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (3.3 moment estimator)

**Depends on:** Definition (3.2 dataset and sample), Definition (3.3 sample mean)

**Statement.**
Now suppose that we are interested in a set of population expectations of possibly nonlinear functions of a random vector $Y$, say $\mu=𝔼[h(Y)]$. For example, we may be interested in the first two moments of $Y, 𝔼[Y]$ and $𝔼\left[Y^{2}\right]$. In this case the natural estimator is the vector of sample means,

$$
    \widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}\right) .
$$

We call $\widehat{\mu}$ the **moment estimator** for $\mu$.

**Note (addendum).** Mathematical completion: Let $Y, Y _ {1}, \dots, Y _ {n} : (\Omega, ℱ, ℙ) \to ℝ^{d}$ be Borel measurable and let $h : ℝ^{d} \to ℝ^{m}$ be Borel measurable; then for $n \ge 1$, $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i}) : \Omega \to ℝ^{m}$ is Borel measurable without moment restrictions, while existence of the target parameter $\mu = 𝔼[h(Y)] \in ℝ^{m}$ requires $𝔼\Vert h(Y)\Vert _ {2} \lt \infty$ (equivalently $𝔼\vert h _ {j}(Y)\vert \lt \infty$ for each coordinate $j = 1, \dots, m$).

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 70-76; manuscript p. 63.

---

### Definition (3.3 plug-in estimator)

**Depends on:** Definition (3.3 moment estimator)

**Statement.**
In general, many parameters of interest can be written as a function of moments of $Y$. Notationally, $\beta=g(\mu)$ and $\mu=𝔼[h(Y)]$. Here, $Y$ are the random variables, $h(Y)$ are functions (transformations) of the random variables, and $\mu$ is the expectation of these functions. $\beta$ is the parameter of interest, and is the (nonlinear) function $g(\cdot)$ of these expectations.

In this context a natural estimator of $\beta$ is obtained by replacing $\mu$ with $\widehat{\mu}$. Thus $\widehat{\beta}=g(\widehat{\mu})$. The estimator $\widehat{\beta}$ is often called a **plug-in estimator**. We also call $\widehat{\beta}$ a moment, or moment-based, estimator of $\beta$ since it is a natural extension of the moment estimator $\widehat{\mu}$.

**Note (addendum).** Mathematical completion: Let $h : ℝ^{d} \to ℝ^{m}$ be Borel measurable with $\mu = 𝔼[h(Y)] \in D _ {g}$ and let $g : D _ {g} \to ℝ^{k}$ be Borel measurable on its domain $D _ {g} \subseteq ℝ^{m}$. Crucially, even when $\mu \in D _ {g}$, the finite-sample moment vector $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i})$ need not lie in $D _ {g}$ for every realization or sample size: for OLS, $\mu = (𝑸 _ {XX}, 𝑸 _ {XY})$ lies in $D _ {g} = \lbrace 𝑨 \in ℝ^{k \times k} : \det 𝑨 \ne 0\rbrace \times ℝ^{k}$ whenever $𝑸 _ {XX} \gt 0$, yet $\widehat{𝑸} _ {XX} = n^{-1}\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime}$ is deterministically singular for all $n \lt k$ and can be singular with positive probability for any finite $n \ge k$ when $X$ has discrete support (e.g., Bernoulli dummy regressors). When $D _ {g}$ is open in $ℝ^{m}$, $\mu \in D _ {g}$, and $\widehat{\mu} \xrightarrow{p} \mu$, one has $ℙ[\widehat{\mu} \in D _ {g}] \to 1$ so $\widehat{\beta} = g(\widehat{\mu})$ is well-defined with probability approaching one.

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 86-88; manuscript p. 63.

---

### Definition (3.4 sum of squared errors)

**Depends on:** Definition (3.2 population linear projection), Definition (3.3 moment estimator)

**Statement.**
The linear projection coefficient $\beta$ is defined in (3.3) as the minimizer of the expected squared error $S(\beta)$ defined in (3.4). For given $\beta$, the expected squared error is the expectation of the squared error $\left(Y-X^{\prime} \beta\right)^{2}$. The moment estimator of $S(\beta)$ is the sample average:

$$
    \widehat{S}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}=\frac{1}{n} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (3.6)
$$

where

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}
$$

is called the **sum of squared errors** function.

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b), \qquad (3.3)
$$

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] . \qquad (3.4)
$$

**Note (addendum).** Mathematical completion: For any $n \ge 1$ and deterministic or random sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n} \subset ℝ \times ℝ^{k}$, $\mathop{\mathrm{SSE}}\nolimits(\beta) = \sum _ {i=1}^{n}(Y _ {i} - X _ {i}^{\prime}\beta)^{2}$ and $\widehat{S}(\beta) = n^{-1}\mathop{\mathrm{SSE}}\nolimits(\beta)$ are nonnegative $C^{\infty}$ convex quadratic functions on $ℝ^{k}$ (since $\nabla^{2}\mathop{\mathrm{SSE}}\nolimits(\beta) = 2\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} \ge 0$ by item 1 of `Theorem A.4`), well-defined pointwise without population moment assumptions; under `Assumption 3.1` with $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert _ {2}^{2} \lt \infty$, linearity of expectation gives $𝔼[\widehat{S}(\beta)] = S(\beta)$ for every fixed $\beta \in ℝ^{k}$.

**Note.** Section 3.4 Least Squares Estimator. Source passage: Ch_03/Ch_03.md, lines 100-112; manuscript p. 63.

---

### Definition 3.1

**Depends on:** Definition (3.4 sum of squared errors)

**Statement.**
**Definition 3.1** The **least squares estimator** is $\widehat{\beta}=\underset{\beta \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} \widehat{S}(\beta)$ where $\widehat{S}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}$.

**Note (addendum).** Mathematical completion: Because $ℝ^{k}$ is non-compact, an `argmin` over $ℝ^{k}$ can in general be empty or multi-valued (cf. `Definition (22.1 m-estimator and criterion function)`), but for the quadratic criterion $\widehat{S}(\beta) = n^{-1}\Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2}$ ($n \ge 1$), $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} \widehat{S}(\beta) = \lbrace\beta \in ℝ^{k} : 𝑿^{\prime}𝑿\beta = 𝑿^{\prime}𝒀\rbrace$ is **always nonempty** for every $(𝒀, 𝑿) \in ℝ^{n} \times ℝ^{n \times k}$ because $𝑿\beta$ ranges over the finite-dimensional closed subspace $\mathop{\mathrm{col}}\nolimits(𝑿) \subseteq ℝ^{n}$, which admits a unique closest point to $𝒀$ (Magnus and Neudecker (2019, Theorem 11.34)). The minimizer set is a singleton $\lbrace\widehat{\beta}\rbrace$ if and only if $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (`Theorem 3.1`), on which open Borel event $\lbrace\det(𝑿^{\prime}𝑿) \gt 0\rbrace$ the map $(𝒀, 𝑿) \mapsto (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is rational and hence Borel measurable (and globally across all ranks, the minimum-Euclidean-norm least squares selector $𝑿^{-}𝒀$ via `Definition (A.6 Moore-Penrose generalized inverse)` is Borel measurable on $ℝ^{n} \times ℝ^{n \times k}$).

**Note.** The following paragraph calls the same estimator least squares (LS) and ordinary least squares (OLS). Section 3.4 Least Squares Estimator. Source passage: Ch_03/Ch_03.md, lines 118-118; manuscript p. 64.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (3.5 scalar least squares coefficient)

**Depends on:** Definition 3.1

**Regime.** Deterministic scalar regression through the origin with a positive sum of squared regressors.

**Delivers.** The ratio of the sample cross-product to the regressor sum of squares minimizes squared error.

**Statement.**
Thus the minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ is

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} X _ {i} Y _ {i}}{\sum _ {i=1}^{n} X _ {i}^{2}} . \qquad (3.7)
$$

Technically, the estimator $\widehat{\beta}$ in (3.7) only exists if the denominator is non-zero. Since it is a sum of squares it is necessarily non-negative. Thus $\widehat{\beta}$ exists if $\sum _ {i=1}^{n} X _ {i}^{2}\gt0$.

**Proof.**
The sum of squared errors is the function

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i} \beta\right)^{2}=\left(\sum _ {i=1}^{n} \mkern0mu Y _ {i}^{2}\right)-2 \beta\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right)+\beta^{2}\left(\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right) .
$$

The OLS estimator $\widehat{\beta}$ minimizes this function. From elementary algebra we know that the minimizer of the quadratic function $a-2 b x+c x^{2}$ is $x=b / c$.

**Note (addendum).** Mathematical completion (valid proof of global unique minimization and degenerate counterexample): Assume $n \ge 1$, real pairs $(Y _ {i}, X _ {i}) \in ℝ \times ℝ$ ($1 \le i \le n$), and $c := \sum _ {i=1}^{n} X _ {i}^{2} \gt 0$ (equivalently $(X _ {1}, \dots, X _ {n})^{\prime} \ne 𝟎 _ {n}$). Setting $a := \sum _ {i=1}^{n} Y _ {i}^{2}$, $b := \sum _ {i=1}^{n} X _ {i}Y _ {i}$, and $\widehat{\beta} := b/c$, completing the square yields $\mathop{\mathrm{SSE}}\nolimits(\beta) = a - 2b\beta + c\beta^{2} = (a - b^{2}/c) + c(\beta - \widehat{\beta})^{2} = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) + (\sum _ {i=1}^{n} X _ {i}^{2})(\beta - \widehat{\beta})^{2}$ for every $\beta \in ℝ$. Because $c \gt 0$ and $(\beta - \widehat{\beta})^{2} \gt 0$ for all $\beta \ne \widehat{\beta}$, $\mathop{\mathrm{SSE}}\nolimits(\beta) \gt \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$ strictly for all $\beta \ne \widehat{\beta}$, proving without calculus that $\widehat{\beta} = (\sum _ {i=1}^{n} X _ {i}Y _ {i})/(\sum _ {i=1}^{n} X _ {i}^{2})$ is the **unique** global minimizer on $ℝ$ with minimized value $\mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) = \sum _ {i=1}^{n} Y _ {i}^{2} - (\sum _ {i=1}^{n} X _ {i}Y _ {i})^{2}/(\sum _ {i=1}^{n} X _ {i}^{2}) \ge 0$ (recovering `Result (Schwarz Inequality B.12)`). Dropping $\sum _ {i=1}^{n} X _ {i}^{2} \gt 0$ falsifies uniqueness and (3.7): if $X _ {1} = \dots = X _ {n} = 0$, then $\mathop{\mathrm{SSE}}\nolimits(\beta) \equiv \sum _ {i=1}^{n} Y _ {i}^{2}$ is constant so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ} \mathop{\mathrm{SSE}}\nolimits(\beta) = ℝ$, while (3.7) is ${0}/0$ undefined.

**Note.** Section 3.5 expands the objective and identifies the minimizer of the scalar quadratic immediately before (3.7). Section 3.5 Solving for Least Squares with One Regressor. Source passage: Ch_03/Ch_03.md, lines 139-143, 160-160; proof lines 130-134, 138-138; manuscript p. 64-65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L148-L184)

---

### Result (3.5 intercept-only least squares)

**Depends on:** Result (3.5 scalar least squares coefficient), Definition (3.3 sample mean)

**Regime.** Deterministic regression with the sole regressor equal to one.

**Delivers.** The OLS intercept equals the sample mean of the outcome.

**Statement.**
This shows that the OLS estimator in the intercept-only model is the sample mean.

**Proof.**
The intercept-only model is the special case $X _ {i}=1$. In this case we find

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} 1 Y _ {i}}{\sum _ {i=1}^{n} 1^{2}}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}=\bar{Y}, \qquad (3.8)
$$

the sample mean of $Y _ {i}$. Here, as is common, we put a bar $\text{"}-$" over $Y$ to indicate that the quantity is a sample mean.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in ℝ$. Setting $X _ {i} = 1$ ($1 \le i \le n$) gives $\sum _ {i=1}^{n} X _ {i}^{2} = n \gt 0$, satisfying the positivity hypothesis of `Result (3.5 scalar least squares coefficient)` and yielding $\widehat{\beta} = \bar{Y}$ with global uniqueness via $\sum _ {i=1}^{n}(Y _ {i} - \beta)^{2} = \sum _ {i=1}^{n}((Y _ {i} - \bar{Y}) + (\bar{Y} - \beta))^{2} = \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} + n(\beta - \bar{Y})^{2}$ since $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y}) = 0$.

**Note.** The text substitutes ones into the scalar coefficient formula and simplifies the ratio in (3.8). Section 3.5 Solving for Least Squares with One Regressor. Source passage: Ch_03/Ch_03.md, lines 154-154; proof lines 147-153; manuscript p. 65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L186-L216)

---

### Result (3.6 moment representation of least squares)

**Depends on:** Definition (3.3 moment estimator), Definition (3.3 plug-in estimator), Definition (3.2 population linear projection), Definition 3.1

**Regime.** Sample analogues of the projection moments with an invertible regressor second-moment matrix.

**Delivers.** The plug-in moment estimator equals the least squares coefficient.

**Statement.**
The moment estimator of $\beta$ replaces the population moments in (3.1) with the sample moments:

$$
    \begin{aligned}
    \widehat{\beta} & =\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X Y} \cr
    & =\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right)
    \end{aligned}
$$

which is identical with (3.11).

**Referenced equations:**

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (3.1)
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

**Proof.**
Alternatively, equation (3.1) writes the projection coefficient $\beta$ as an explicit function of the population moments $𝑸 _ {X Y}$ and $𝑸 _ {X X}$. Their moment estimators are the sample moments

$$
    \begin{aligned}
    & \widehat{𝑸} _ {X Y}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i} \cr
    & \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $(Y _ {i}, X _ {i}) \in ℝ \times ℝ^{k}$ ($1 \le i \le n$), and $𝑺 := \sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} \gt 0$ (necessitating $n \ge k$ since $\mathop{\mathrm{rank}}\nolimits(𝑺) \le \min(n, k){}$). Because $n \gt 0$, $\widehat{𝑸} _ {XX} = n^{-1}𝑺 \gt 0$ is nonsingular with $(n^{-1}𝑺)(n𝑺^{-1}) = 𝑰 _ {k}$, so unique two-sided inversion (`Definition (A.6 matrix rank nonsingularity and inverse)`) gives $\widehat{𝑸} _ {XX}^{-1} = n𝑺^{-1}$ and $\widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY} = (n𝑺^{-1})(n^{-1}\sum _ {i=1}^{n} X _ {i}Y _ {i}) = 𝑺^{-1}(\sum _ {i=1}^{n} X _ {i}Y _ {i})$, matching (3.11); equivalently, $\widehat{\beta}$ is the exact linear projection coefficient (3.1) of `Theorem 2.9` evaluated under the empirical probability distribution $\widehat{F} _ {n} = n^{-1}\sum _ {i=1}^{n}\delta _ {(Y _ {i}, X _ {i})}$.

**Note.** The sample moments introduced immediately before the statement are substituted and the two factors of sample size cancel in the statement's display. The sample moments used here are defined at the end of folio 67. Section 3.6 Solving for Least Squares with Multiple Regressors. Source passage: Ch_03/Ch_03.md, lines 228-238; proof lines 219-226; manuscript p. 68.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L232-L251)

---

### Theorem 3.1

**Depends on:** Definition 3.1, Definition (3.4 sum of squared errors)

**Regime.** Deterministic least squares with positive definite regressor cross-product matrix.

**Delivers.** Uniqueness and an explicit algebraic solution for the OLS coefficient.

**Statement.**
**Theorem 3.1** If $\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\gt0$, the least squares estimator is unique and equals

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) .
$$

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b), \qquad (3.3)
$$

**Proof.**
The sum of squared errors can be written as

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n} Y _ {i}^{2}-2 \beta^{\prime} \sum _ {i=1}^{n} X _ {i} Y _ {i}+\beta^{\prime} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \beta .
$$

The least squares estimator $\widehat{\beta}$ minimizes $\mathop{\mathrm{SSE}}\nolimits(\beta)$. A simple way to find the minimum is by solving the first-order conditions. The latter are

$$
    0=\frac{\partial}{\partial \beta} \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})=-2 \sum _ {i=1}^{n} X _ {i} Y _ {i}+2 \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta} . \qquad (3.9)
$$

We have written this using a single expression, but it is actually a system of $k$ equations with $k$ unknowns (the elements of $\widehat{\beta}$ ).

The solution for $\widehat{\beta}$ may be found by solving the system of $k$ equations in (3.9). We can write this solution compactly using matrix algebra. Dividing (3.9) by 2 we obtain

$$
    \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta}=\sum _ {i=1}^{n} X _ {i} Y _ {i} . \qquad (3.10)
$$

This is a system of equations of the form $𝑨 𝒃=𝒄$ where $𝑨$ is $k \times k$ and $𝒃$ and $𝒄$ are $k \times 1$. The solution is $𝒃=𝑨^{-1} 𝒄$, and can be obtained by pre-multiplying $𝑨 𝒃=𝒄$ by $𝑨^{-1}$ and using the matrix inverse property $𝑨^{-1} 𝑨=𝑰 _ {k}$. Applied to (3.10) we find an explicit formula for the least squares estimator

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

This is the natural estimator of the best linear projection coefficient $\beta$ defined in (3.3), and could also be called the **linear projection estimator**.

Recall that we claimed that $\widehat{\beta}$ in (3.11) is the minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$, and found it by solving the first-order conditions. To be complete we should verify the second-order conditions. We calculate that

$$
    \frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \mathop{\mathrm{SSE}}\nolimits(\beta)=2 \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}
$$

which is a positive semi-definite matrix. If actually positive definite, then the second-order condition for minimization is satisfied, in which case $\widehat{\beta}$ is the unique minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$.

Technically, the estimator $\widehat{\beta}$ is unique and equals (3.11) only if the inverted matrix is actually invertible, which holds if (and only if) this matrix is positive definite. This excludes the case that $X _ {i}$ contains redundant regressors. This will be discussed further in Section 3.24.

**Note (addendum).** Mathematical completion (rank equivalence, calculus-free global minimization, and rank-deficient characterization): Let $n, k \ge 1$, $𝒀 = (Y _ {1}, \dots, Y _ {n})^{\prime} \in ℝ^{n}$, and $𝑿 = [X _ {1} \cdots X _ {n}]^{\prime} \in ℝ^{n \times k}$, so $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} = 𝑿^{\prime}𝑿$ and $\sum _ {i=1}^{n} X _ {i}Y _ {i} = 𝑿^{\prime}𝒀$. (1) *Exact rank equivalence*: For any $v \in ℝ^{k}$, $v^{\prime}(𝑿^{\prime}𝑿)v = \Vert 𝑿v\Vert _ {2}^{2} \ge 0$, so $𝑿^{\prime}𝑿v = 𝟎 _ {k} \implies v^{\prime}𝑿^{\prime}𝑿v = \Vert 𝑿v\Vert _ {2}^{2} = 0 \implies 𝑿v = 𝟎 _ {n} \implies 𝑿^{\prime}𝑿v = 𝟎 _ {k}$; hence $\ker(𝑿^{\prime}𝑿) = \ker(𝑿)$, rank-nullity gives $\mathop{\mathrm{rank}}\nolimits(𝑿^{\prime}𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le \min(n, k)$ (Horn and Johnson (2012, Section 0.4.6)), and $𝑿^{\prime}𝑿 \gt 0 \iff (\forall v \ne 𝟎 _ {k},\thinspace \Vert 𝑿v\Vert _ {2}^{2} \gt 0) \iff \ker(𝑿) = \lbrace 𝟎 _ {k}\rbrace \iff \mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (which requires $n \ge k$ and makes $(𝑿^{\prime}𝑿)^{-1}$ exist by item 2 of `Theorem A.4`). (2) *Algebraic global unique minimization without calculus*: Set $\widehat{\beta} := (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ and $\widehat{𝒆} := 𝒀 - 𝑿\widehat{\beta}$, which satisfies Pythagorean orthogonality $𝑿^{\prime}\widehat{𝒆} = 𝑿^{\prime}𝒀 - (𝑿^{\prime}𝑿)(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = 𝟎 _ {k}$. For every $\beta \in ℝ^{k}$, writing $𝒀 - 𝑿\beta = \widehat{𝒆} - 𝑿(\beta - \widehat{\beta})$ expands $\mathop{\mathrm{SSE}}\nolimits(\beta) = \Vert\widehat{𝒆} - 𝑿(\beta - \widehat{\beta})\Vert _ {2}^{2} = \Vert\widehat{𝒆}\Vert _ {2}^{2} - 2(\beta - \widehat{\beta})^{\prime}𝑿^{\prime}\widehat{𝒆} + (\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta}) = \Vert 𝒀 - 𝑿\widehat{\beta}\Vert _ {2}^{2} + (\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta})$. Because $𝑿^{\prime}𝑿 \gt 0$, the quadratic form $(\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta}) \gt 0$ for every $\beta \ne \widehat{\beta}$, proving directly that $\widehat{\beta}$ is the unique **global** minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $\widehat{S}(\beta) = n^{-1}\mathop{\mathrm{SSE}}\nolimits(\beta)$ over $ℝ^{k}$ (in the printed calculus proof, local positivity of the constant Hessian $2𝑿^{\prime}𝑿 \gt 0$ upgrades to global strict convexity via exact second-order Taylor expansion using items 1, 3, and 4 of `Theorem A.6`). (3) *Rank-deficient regime (*$\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$): Since $\mathop{\mathrm{col}}\nolimits(𝑿^{\prime}) = \mathop{\mathrm{col}}\nolimits(𝑿^{\prime}𝑿)$, the normal equations $𝑿^{\prime}𝑿b = 𝑿^{\prime}𝒀$ remain consistent for every $(𝒀, 𝑿)$, and $\mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} \mathop{\mathrm{SSE}}\nolimits(b) = \lbrace b \in ℝ^{k} : 𝑿^{\prime}𝑿b = 𝑿^{\prime}𝒀\rbrace = \lbrace 𝑿^{-}𝒀 + (𝑰 _ {k} - 𝑿^{-}𝑿)q : q \in ℝ^{k}\rbrace$ (`Definition (A.6 Moore-Penrose generalized inverse)`; Magnus and Neudecker (2019, Theorem 11.34)) is an infinite affine subspace of dimension $k - \mathop{\mathrm{rank}}\nolimits(𝑿) \ge 1$, yet every solution $b$ yields the **same unique fitted vector** $\widehat{𝒀} = 𝑿b = 𝑿𝑿^{-}𝒀$ (Magnus and Neudecker (2019, Theorem 2.6); e.g., at $n = 1, k = 2, X _ {1} = (1, 1)^{\prime}, Y _ {1} = 2$, every $b = (t, 2 - t)^{\prime}$ minimizes $\mathop{\mathrm{SSE}}\nolimits(b) = 0$ and gives $\widehat{Y} _ {1} = 2$).

**Note.** Section 3.6 uses the first-order conditions and the Hessian. The paragraph before the box states the invertibility condition. The author also calls this the linear projection estimator. Section 3.6 Solving for Least Squares with Multiple Regressors. Source passage: Ch_03/Ch_03.md, lines 242-246; proof lines 170-174, 181-201, 207-213, 240-240; manuscript p. 68.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L345-L362). Also: [`theorem_3_1_rank_free`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L398-L468)

---

### Definition (3.8 fitted value and residual)

**Depends on:** Definition 3.1

**Statement.**
As a by-product of estimation we define the **fitted value** $\widehat{Y} _ {i}=X _ {i}^{\prime} \widehat{\beta}$ and the **residual**

$$
    \widehat{e} _ {i}=Y _ {i}-\widehat{Y} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} . \qquad (3.14)
$$

Sometimes $\widehat{Y} _ {i}$ is called the predicted value but this is a misleading label. The fitted value $\widehat{Y} _ {i}$ is a function of the entire sample including $Y _ {i}$, and thus cannot be interpreted as a valid prediction of $Y _ {i}$. It is thus more accurate to describe $\widehat{Y} _ {i}$ as a *fitted* rather than a *predicted* value.

Note that $Y _ {i}=\widehat{Y} _ {i}+\widehat{e} _ {i}$ and

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i} . \qquad (3.15)
$$

We make a distinction between the **error** $e _ {i}$ and the **residual** $\widehat{e} _ {i}$. The error $e _ {i}$ is unobservable while the residual $\widehat{e} _ {i}$ is an estimator. These two variables are frequently mislabeled which can cause confusion.

**Note (addendum).** Mathematical completion: Even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ so the least squares minimizer $\widehat{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} \widehat{S}(b)$ is non-unique, the fitted values $\widehat{Y} _ {i} = X _ {i}^{\prime}\widehat{\beta} = (𝑿𝑿^{-}𝒀) _ {i}$ and residuals $\widehat{e} _ {i} = Y _ {i} - \widehat{Y} _ {i}$ in (3.14)–(3.15) are **uniquely determined** across all normal-equation solutions $\widehat{\beta}$, because $𝑿^{\prime}𝑿(b _ {1} - b _ {2}) = 𝟎 _ {k} \implies \Vert 𝑿(b _ {1} - b _ {2})\Vert _ {2}^{2} = 0 \implies 𝑿b _ {1} = 𝑿b _ {2}$ (`Theorem 3.1`; Magnus and Neudecker (2019, Theorem 2.6)). Under full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, the exact sensitivity of $\widehat{Y} _ {i}$ to observation $Y _ {i}$ is $\frac{\partial \widehat{Y} _ {i}}{\partial Y _ {i}} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = h _ {ii} \ge 0$ (which is $\ge 1/n \gt 0$ whenever $𝑿$ contains an intercept, `Theorem 3.6`), formalizing why $\widehat{Y} _ {i}$ depends on $Y _ {i}$.

**Note.** Section 3.8 Least Squares Residuals. Source passage: Ch_03/Ch_03.md, lines 348-362; manuscript p. 70.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (3.8 residual orthogonality and zero mean)

**Depends on:** Definition (3.8 fitted value and residual), Theorem 3.1

**Regime.** Deterministic least squares under the normal equations. A constant is included for the zero-mean conclusion.

**Delivers.** The regressor-residual sample cross-product vanishes and residuals sum to zero with an intercept.

**Statement.**
Equation (3.9) implies that

$$
    \sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i}=0 . \qquad (3.16)
$$

When $X _ {i}$ contains a constant an implication of (3.16) is

$$
    \frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}=0 . \qquad (3.17)
$$

Thus the residuals have a sample mean of zero and the sample correlation between the regressors and the residual is zero. These are algebraic results and hold true for all linear regression estimates.

**Referenced equations:**

$$
    0=\frac{\partial}{\partial \beta} \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})=-2 \sum _ {i=1}^{n} X _ {i} Y _ {i}+2 \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta} . \qquad (3.9)
$$

$$
    \widehat{e} _ {i}=Y _ {i}-\widehat{Y} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} . \qquad (3.14)
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

**Proof.**
To see this by a direct calculation, using (3.14) and (3.11),

$$
    \begin{aligned}
    \sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i} & =\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right) \cr
    & =\sum _ {i=1}^{n} X _ {i} Y _ {i}-\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta} \cr
    & =\sum _ {i=1}^{n} X _ {i} Y _ {i}-\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \cr
    & =\sum _ {i=1}^{n} X _ {i} Y _ {i}-\sum _ {i=1}^{n} X _ {i} Y _ {i}=0.
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $(Y _ {i}, X _ {i}) \in ℝ \times ℝ^{k}$ ($1 \le i \le n$). (1) *Normal-equation generality*: Because $\sum _ {i=1}^{n} X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta}) = 𝟎 _ {k}$ is identical to (3.10), residual orthogonality (3.16) holds for **every** least squares minimizer $\widehat{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} \mathop{\mathrm{SSE}}\nolimits(b)$ even when $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime}$ is singular (whereas the printed substitution of (3.11) additionally uses $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} \gt 0$). (2) *Constant-in-span condition for (3.17)*: More generally than having a literal column of ones, whenever $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$—i.e., there exists $c \in ℝ^{k}$ such that $c^{\prime}X _ {i} = 1$ for all $i = 1, \dots, n$ (e.g., an intercept or a complete set of mutually exclusive and exhaustive dummy indicators)—pre-multiplying (3.16) by $c^{\prime}$ gives $\sum _ {i=1}^{n} \widehat{e} _ {i} = \sum _ {i=1}^{n}(c^{\prime}X _ {i})\widehat{e} _ {i} = c^{\prime}\sum _ {i=1}^{n} X _ {i}\widehat{e} _ {i} = 0$, proving (3.17). Dropping $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ falsifies (3.17): for $n = 2, k = 1, X = (1, 2)^{\prime}, Y = (1, 1)^{\prime}$, $\widehat{\beta} = 3/5$ and $\widehat{e} = (2/5, -1/5)^{\prime}$ give $n^{-1}\sum _ {i=1}^{2}\widehat{e} _ {i} = 1/10 \ne 0$. (3) *Zero sample correlation conditions*: For the $j$-th regressor $X _ {j i}$, the centered sample covariance $n^{-1}\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})(\widehat{e} _ {i} - \bar{\widehat{e}}) = n^{-1}\sum _ {i=1}^{n} X _ {ji}\widehat{e} _ {i} - \bar{X} _ {j}\bar{\widehat{e}}$ vanishes whenever $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ (since $\bar{\widehat{e}} = 0$), whereas the **sample correlation** $\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})(\widehat{e} _ {i} - \bar{\widehat{e}})/\sqrt{\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2}\sum _ {i=1}^{n}(\widehat{e} _ {i} - \bar{\widehat{e}})^{2}}$ is well-defined and equal to ${0}$ only if $\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2} \gt 0$ (excluding the constant regressor itself, for which ${0}/0$ is undefined) and $\sum _ {i=1}^{n}(\widehat{e} _ {i} - \bar{\widehat{e}})^{2} \gt 0$; moreover, when $𝟏 _ {n} \notin \mathop{\mathrm{col}}\nolimits(𝑿)$, centered sample correlation can be nonzero (in the $n = 2$ example above, $\sum _ {i=1}^{2}(X _ {i} - \bar{X})(\widehat{e} _ {i} - \bar{\widehat{e}}) = -3/10 \ne 0$).

**Note.** Section 3.8 substitutes the fitted residual and coefficient. The constant-regressor consequence follows directly after the cancellation. Section 3.8 Least Squares Residuals. Source passage: Ch_03/Ch_03.md, lines 364-368, 381-387; proof lines 370-379; manuscript p. 71.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L376-L396)

---

### Result (3.9 least squares with demeaned regressors)

**Depends on:** Result (3.8 residual orthogonality and zero mean), Definition (3.3 sample mean)

**Regime.** Deterministic least squares with a separate intercept and an invertible centered regressor cross-product.

**Delivers.** The slope equals the no-intercept coefficient from centered data.

**Statement.**
Solving for $\widehat{\beta}$ we find

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} X _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\bar{Y}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(Y _ {i}-\bar{Y}\right)\right) . \qquad (3.18)
    \end{aligned}
$$

Thus the OLS estimator for the slope coefficients is OLS with demeaned data and no intercept. The representation (3.18) is known as the demeaned formula for the least squares estimator.

**Referenced equations:**

$$
    \sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i}=0 . \qquad (3.16)
$$

**Proof.**
Sometimes it is useful to separate the constant from the other regressors and write the linear projection equation in the format

$$
    Y _ {i}=X _ {i}^{\prime} \beta+\alpha+e _ {i}
$$

where $\alpha$ is the intercept and $X _ {i}$ does not contain a constant. The least squares estimates and residuals can be written as $Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{\alpha}+\widehat{e} _ {i}$.

In this case (3.16) can be written as the equation system

$$
    \begin{aligned}
    \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}-\widehat{\alpha}\right) & =0 \cr
    \sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}-\widehat{\alpha}\right) & =0 .
    \end{aligned}
$$

The first equation implies

$$
    \widehat{\alpha}=\bar{Y}-\bar{X}^{\prime} \widehat{\beta} .
$$

Subtracting from the second we obtain

$$
    \sum _ {i=1}^{n} X _ {i}\left(\left(Y _ {i}-\bar{Y}\right)-\left(X _ {i}-\bar{X}\right)^{\prime} \widehat{\beta}\right)=0.
$$

**Note (addendum).** Mathematical completion: Let $n \ge k + 1$ ($k \ge 1$) and write the augmented design as $\widetilde{𝑿} := [𝟏 _ {n}\mkern5mu 𝑿] \in ℝ^{n \times (k+1)}$ where $X _ {i} \in ℝ^{k}$ ($1 \le i \le n$). (1) *Exact Schur-complement invertibility equivalence*: By block Gaussian elimination (`Result (A.6 partitioned matrix inverse)`; Horn and Johnson (2012, Section 0.8.5)), $\widetilde{𝑿}^{\prime}\widetilde{𝑿} = \bigl[\substack{n\cr n\bar{X}}\mkern4mu \substack{n\bar{X}^{\prime}\cr \sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime}}\bigr]$ has Schur complement of $n \gt 0$ equal to $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} - n\bar{X}\bar{X}^{\prime} = \sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime}$, so $\mathop{\mathrm{rank}}\nolimits([𝟏 _ {n}\mkern5mu 𝑿]) = k + 1 \iff \widetilde{𝑿}^{\prime}\widetilde{𝑿} \gt 0 \iff \sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime} \gt 0$ (no non-trivial linear combination $c^{\prime}X _ {i}$ with $c \ne 𝟎 _ {k}$ is constant across $i = 1, \dots, n$). (2) *Verification of intermediate steps in (3.18)*: Substituting $\widehat{\alpha} = \bar{Y} - \bar{X}^{\prime}\widehat{\beta}$ directly into $Y _ {i} - X _ {i}^{\prime}\widehat{\beta} - \widehat{\alpha}$ gives $(Y _ {i} - \bar{Y}) - (X _ {i} - \bar{X})^{\prime}\widehat{\beta}$, yielding $\sum _ {i=1}^{n} X _ {i}(X _ {i} - \bar{X})^{\prime}\widehat{\beta} = \sum _ {i=1}^{n} X _ {i}(Y _ {i} - \bar{Y})$; then using $\sum _ {i=1}^{n}(X _ {i} - \bar{X}) = 𝟎 _ {k}$ and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y}) = 0$ establishes $\sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime} = \sum _ {i=1}^{n} X _ {i}(X _ {i} - \bar{X})^{\prime} - \bar{X}\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{\prime} = \sum _ {i=1}^{n} X _ {i}(X _ {i} - \bar{X})^{\prime}$ and $\sum _ {i=1}^{n}(X _ {i} - \bar{X})(Y _ {i} - \bar{Y}) = \sum _ {i=1}^{n} X _ {i}(Y _ {i} - \bar{Y}) - \bar{X}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y}) = \sum _ {i=1}^{n} X _ {i}(Y _ {i} - \bar{Y})$, justifying both lines of (3.18).

**Note.** The preceding system separates the intercept condition and substitutes its solution into the slope condition. Section 3.9 Demeaned Regressors. Source passage: Ch_03/Ch_03.md, lines 420-429; proof lines 391-418; manuscript p. 71-72.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L993-L1078)

---

[Next part](part_02.md)
