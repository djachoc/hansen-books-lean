<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — notation.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Definition); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Definition (notation: Notation)

**Depends on:** none

**Statement.**
Real numbers (elements of the real line $ℝ$, also called **scalars**) are written using lower case italics such as $x$.

Vectors (elements of $ℝ^{k}$) are typically written by lower case italics such as $x$, and sometimes using lower case bold italics such as $𝒙$ (for matrix algebra expressions), For example, we write

$$
    x=\left(\begin{array}{c}
    x _ {1} \cr
    x _ {2} \cr
    \vdots \cr
    x _ {k}
    \end{array}\right) .
$$

Vectors by default are written as column vectors. The **transpose** of $x$ is the row vector

$$
    x^{\prime}=\left(\begin{array}{llll}
    x _ {1} & x _ {2} & \cdots & x _ {m}
    \end{array}\right) .
$$

There is diversity between fields concerning the choice of notation for the transpose. The notation $x^{\prime}$ is the most common in econometrics. In statistics and mathematics the notation $x^{\top}$ is typically used, or occassionally $x^{t}$.

Matrices are written using upper case bold italics. For example

$$
    𝑨=\left[\begin{array}{ll}
    a _ {11} & a _ {12} \cr
    a _ {21} & a _ {22}
    \end{array}\right] .
$$

Random variables and vectors are written using upper case italics such as $X$.

We typically use Greek letters such as ${\beta, \theta}$, and $\sigma^{2}$ to denote parameters of a probability model. Estimators are typically denoted by putting a hat “^”, tilde “~” or bar “-” over the corresponding letter, e.g. $\widehat{\beta}$ and $\widetilde{\beta}$ are estimators of $\beta$.

**Note (printed slip).** The displayed transpose is printed with last component x_m, while the column vector it transposes ends in x_k. Read x_k.

**Note (addendum).** Mathematical completion: Under the default column-vector convention (matching `hansen_2022_probabilitystatistics :: Definition (notation: Notation)`), $x \in ℝ^{k}$ ($k \ge 1$) is identified with a $k \times 1$ matrix (`Matrix.col` in `Mathlib`), $x^{\prime}$ with a $1 \times k$ row matrix (`Matrix.row`), and ${1 \times 1}$ matrices with scalars in $ℝ$, so $x^{\prime}y = \sum _ {j=1}^{k}x _ {j}y _ {j} \in ℝ$ (`dotProduct`) is the Euclidean inner product and $xy^{\prime} \in ℝ^{k \times k}$ is the rank-one outer product. Crucially for matrix calculus and delta-method formulas across the volume, for scalar $g : ℝ^{k} \to ℝ$ the gradient $\frac{\partial}{\partial\beta}g(\beta) \in ℝ^{k \times 1}$ is a column vector and $\frac{\partial}{\partial\beta^{\prime}}g(\beta) = \bigl(\frac{\partial}{\partial\beta}g(\beta)\bigr)^{\prime} \in ℝ^{1 \times k}$ (`Definition (A.20 vector derivative)`), whereas for vector-valued $g : ℝ^{k} \to ℝ^{q}$ Hansen defines $𝑮(\beta) = \frac{\partial}{\partial\beta}g(\beta)^{\prime} \in ℝ^{k \times q}$ (`Theorem A.6`; `Theorem 6.8`), which is the transpose of the standard $q \times k$ Fréchet Jacobian $Dg(\beta) = \frac{\partial}{\partial\beta^{\prime}}g(\beta)$ (`fderiv ℝ g β` in `Mathlib`), so first-order expansions and asymptotic covariances appear in transposed form as $𝑮(\beta)^{\prime}(\widehat{\beta} - \beta)$ and $𝑮^{\prime}𝑽𝑮$. Formalization must also disambiguate overloaded typography by type: lower-case italics ($x$) denote scalars or column vectors, upper-case italics ($X$) denote scalar random variables or $(ℱ, ℬ(ℝ^{k}))$-measurable random vectors $X : \Omega \to ℝ^{k}$ (while upper-case bold $𝑿 \in ℝ^{n \times k}$ in regression chapters stacks transposed observations $X _ {i}^{\prime}$ as rows), prime ($^{\prime}$) denotes both `Matrix.transpose` and univariate differentiation $g^{\prime}(u)$, and estimators $\widehat{\beta}, \widetilde{\beta}$ are Borel-measurable maps of the sample (defined on the event where sample design matrices are nonsingular whenever matrix inversion is invoked).

**Note.** Source passage: Notation/Notation.md, lines 3-37; manuscript p. xxi.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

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

---

### Definition (notation: Greek Alphabet)

**Depends on:** none

**Statement.**
It is common in economics and econometrics to use Greek characters to augment the Latin alphabet. The following table lists the various Greek characters and their pronunciations in English. The second character, when listed, is upper case (except for $\epsilon$ which is an alternative script for $\varepsilon$.)

| Greek Character | Name | Latin Keyboard Equivalent |
| :---: | ---: | :---: |
| $\alpha$ | alpha | a |
| $\beta$ | beta | b |
| ${\gamma, \Gamma}$ | gamma | g |
| ${\delta, \Delta}$ | delta | d |
| ${\varepsilon, \epsilon}$ | epsilon | e |
| $\zeta$ | zeta | z |
| $\eta$ | eta | h |
| ${\theta, \Theta}$ | theta | y |
| $\iota$ | iota | i |
| $\kappa$ | kappa | k |
| ${\lambda, \Lambda}$ | lambda | l |
| $\mu$ | mu | m |
| $\nu$ | nu | n |
| ${\xi, \Xi}$ | xi | x |
| ${\pi, \Pi}$ | pi | p |
| $\rho$ | rho | r |
| ${\sigma, \Sigma}$ | sigma | s |
| $\tau$ | tau | t |
| $\upsilon$ | upsilon | u |
| ${\phi, \Phi}$ | phi | f |
| $\chi$ | chi | x |
| ${\psi, \Psi}$ | psi | c |
| ${\omega, \Omega}$ | omega | w |

**Note.** Source passage: Notation/Notation.md, lines 96-122; manuscript p. xxiv.
