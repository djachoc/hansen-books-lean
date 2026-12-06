[Econometrics: records](../README.md) / [`notation`](README.md)

### Definition (notation: Common Symbols)

**Depends on:** none

**Statement.**
| &nbsp; | &nbsp; |
| :--- | :--- |
| $a$ | scalar |
| $a$ or $𝒂$ | vector |
| $𝑨$ | matrix |
| $X$ | random variable or vector |
| $ℝ$ | real line |
| $ℝ _ {+}$ | positive real line |
| $ℝ^{k}$ | Euclidean $k$ space |
| $ℙ[A]$ | probability |
| $ℙ[A \mid B]$ | conditional probability |
| $F(x)$ | cumulative distribution function |
| $f(x)$ | probability density function |
| $𝔼[X]$ | mathematical expectation |
| $𝔼[Y \mid X=x], 𝔼[Y \mid X]$ | conditional expectation |
| $\mathop{\mathrm{var}}\nolimits[X]$ | variance or covariance matrix |
| $\mathop{\mathrm{var}}\nolimits[Y \mid X=x], \mathop{\mathrm{var}}\nolimits[Y \mid X]$ | conditional variance |
| $\mathop{\mathrm{cov}}\nolimits(X, Y)$ | covariance |
| $𝒫[Y \mid X=x], 𝒫[Y \mid X]$ | best linear predictor |
| $\mathop{\mathrm{corr}}\nolimits(X, Y)$ | correlation |
| $\bar{X}$ | sample mean |
| $\widehat{\sigma}^{2}$ | sample variance |
| $s^{2}$ | biased-corrected sample variance |
| $\widehat{\theta}$ | estimator |
| $s(\widehat{\theta})$ | standard error of estimator |
| $\lim\limits _ {n \rightarrow \infty}$ | limit |
| $\mathop{\mathrm{plim}}\limits _ {n \rightarrow \infty}$ | probability limit |
| $\longrightarrow$ | convergence |
| $\underset{p}{\longrightarrow}$ | convergence in probability |
| $\underset{d}{\longrightarrow}$ | convergence in distribution |
| $L _ {n}(\theta)$ | likelihood function |
| $\ell _ {n}(\theta)$ | log-likelihood function |
| $ℐ _ {\theta}$ | information matrix |
| N(0, 1) | standard normal distribution |
| $\mathrm{N}\left(\mu, \sigma^{2}\right)$ | normal distribution with mean $\mu$ and variance $\sigma^{2}$ |
| $\chi _ {k}^{2}$ | chi-square distribution with $k$ degrees of freedom |
| $𝑰 _ {n}$ | $n \times n$ identity matrix |
| $𝟏 _ {n}$ | $n \times 1$ vector of ones |
| $\mathop{\mathrm{tr}}\nolimits 𝑨$ | trace |
| $𝒂^{\prime}$ or $𝑨^{\prime}$ | vector or matrix transpose |
| $𝑨^{-1}$ | matrix inverse |
| $𝑨\gt0$ | positive definite |
| $𝑨 \geq 0$ | positive semi-definite |
| $\lVert 𝒂\mathclose{\Vert}$ | Euclidean norm |
| $\lVert 𝑨\mathclose{\Vert}$ | matrix norm |
| $\stackrel{\text { def }}{=}$ | definitional equality |
| $\mathbb{1}\lbrace a\rbrace$ | indicator function (1 if $a$ is true, else 0) |
| $\simeq$ | approximate equality |
| $\sim$ | is distributed as |
| $\log (x)$ | natural logarithm |
| $\exp (x)$ | exponential function |
| $\displaystyle\sum _ {i=1}^{n}$ | summation from $i=1$ to $n$ |

**Note (addendum).** Mathematical completion: Precision and well-posedness conventions for Lean 4 / `Mathlib` formalization (extending `hansen_2022_probabilitystatistics :: Definition (notation: Common Symbols)`): (1) *Conditioning, moments, and best linear predictor*: For $𝔼\Vert Y\Vert \lt \infty$, $𝔼[Y \mid X]$ is a $\sigma(X)$-measurable random variable/vector defined $ℙ$-a.s., whereas $m(x) = 𝔼[Y \mid X = x]$ is a Borel-measurable regression function defined $ℙ _ {X}$-a.e. with $m(X) = 𝔼[Y \mid X]$ $ℙ$-a.s.; for $𝔼\Vert X\Vert^{2}, 𝔼\Vert Y\Vert^{2} \lt \infty$, $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[(X - 𝔼[X])(X - 𝔼[X])^{\prime}]$ (and $\mathop{\mathrm{var}}\nolimits[Y \mid X]$) is symmetric positive semi-definite and $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[(X - 𝔼[X])(Y - 𝔼[Y])^{\prime}]$. For scalar $Y$ and $X \in ℝ^{k}$ with $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$, the best linear predictor $𝒫[Y \mid X] = X^{\prime}\beta$ (pointwise $𝒫[Y \mid X = x] = x^{\prime}\beta$) minimizes $𝔼[(Y - X^{\prime}b)^{2}]$ over $b \in ℝ^{k}$ (`Definition 2.5`); the normal equations $𝔼[XX^{\prime}]\beta = 𝔼[XY]$ always determine the $L^{2}(ℙ)$ orthogonal projection $X^{\prime}\beta$ uniquely $ℙ$-a.s., while uniqueness of the coefficient vector $\beta = (𝔼[XX^{\prime}])^{-1}𝔼[XY]$ requires $𝔼[XX^{\prime}] \gt 0$ (`Assumption 2.1`). (2) *Matrix norms, Loewner order, and ones vector*: $𝟏 _ {n} = (1, \dots, 1)^{\prime} \in ℝ^{n}$ satisfies $𝟏 _ {n}^{\prime}𝟏 _ {n} = n$, so for sample matrix $𝑿 \in ℝ^{n \times k}$ ($n \ge 1$) the sample mean is $\bar{X} = n^{-1}𝑿^{\prime}𝟏 _ {n}$ (while bias-corrected $s^{2}$ requires $n \ge 2$). The inequalities $𝑨 \gt 0$ and $𝑨 \geq 0$ denote the Loewner partial order (not entrywise inequalities) on real symmetric matrices $𝑨^{\prime} = 𝑨 \in ℝ^{k \times k}$, meaning $x^{\prime}𝑨x \gt 0$ for all $x \in ℝ^{k} \setminus \lbrace0\rbrace$ (`Matrix.PosDef`, implying $\det 𝑨 \gt 0$ and invertibility $𝑨^{-1}$) and $x^{\prime}𝑨x \ge 0$ for all $x \in ℝ^{k}$ (`Matrix.PosSemidef`), whereas shorthand such as $\Omega \lt \infty$ denotes entrywise finiteness. Vector norm $\lVert 𝒂\mathclose{\Vert} = (𝒂^{\prime}𝒂)^{1/2}$ is the $\ell _ {2}$ norm (`EuclideanSpace ℝ (Fin k)` rather than `Mathlib`'s default `Pi` sup-norm), and unsubscripted matrix norm $\lVert 𝑨\mathclose{\Vert} = \sigma _ {\max}(𝑨) = (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2} = \sup _ {\lVert x\mathclose{\Vert} = 1}\lVert 𝑨x\mathclose{\Vert}$ is the induced spectral ($\ell _ {2}$-operator) norm (`Definition (A.23 spectral norm)`), distinguished from the Frobenius norm $\lVert 𝑨\mathclose{\Vert} _ {F} = (\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨))^{1/2}$ (`Definition (A.23 Frobenius norm)`), with $\lVert 𝑨\mathclose{\Vert} \le \lVert 𝑨\mathclose{\Vert} _ {F} \le \sqrt{\mathop{\mathrm{rank}}\nolimits(𝑨)}\thinspace\lVert 𝑨\mathclose{\Vert}$. (3) *Asymptotic limits, stochastic orders, and domain guards*: $Z _ {n} \underset{p}{\longrightarrow} Z$ (`Definition 6.1`) means $ℙ[\lVert Z _ {n} - Z\mathclose{\Vert} \gt \delta] \to 0$ for all ${\delta \gt 0}$ (making $\mathop{\mathrm{plim}} _ {n\to\infty} Z _ {n}$ unique $ℙ$-a.s., or unique in $ℝ^{k}$ when deterministic), whereas $Z _ {n} \underset{d}{\longrightarrow} Z$ (`Definition 6.2`) is weak convergence of laws $ℙ _ {Z _ {n}} \Rightarrow ℙ _ {Z}$ on $(ℝ^{k}, ℬ(ℝ^{k}))$; in later chapters, $Z _ {n} = o _ {p}(a _ {n})$ and $Z _ {n} = O _ {p}(a _ {n})$ for deterministic $a _ {n} \gt 0$ (`Definition (6.7 little o in probability)`, `Definition (6.7 big O in probability)`) mean $\lVert a _ {n}^{-1}Z _ {n}\mathclose{\Vert} \underset{p}{\longrightarrow} 0$ and $\lim _ {M \to \infty}\limsup _ {n \to \infty}ℙ[\lVert a _ {n}^{-1}Z _ {n}\mathclose{\Vert} \gt M] = 0$. Finally, $ℝ _ {+}$ requires checking ${0}$-inclusion ($(0, \infty)$ vs $[0, \infty){}$) at each use, $\log(x)$ restricts to $x \gt 0$ (unlike `Mathlib`'s totalized `Real.log`), $ℙ[A \mid B]$ requires $ℙ[B] \gt 0$, $\mathrm{N}(\mu, \boldsymbol{\Sigma})$ permits singular symmetric $\boldsymbol{\Sigma} \geq 0$ as a Gaussian measure (admitting a Lebesgue density iff $\boldsymbol{\Sigma} \gt 0$), and $\mathbb{1}\lbrace a\rbrace \in \lbrace0, 1\rbrace$ applies to measurable events or decidable predicates.

**Note.** Source passage: Notation/Notation.md, lines 41-92; manuscript p. xxii-xxiii.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
