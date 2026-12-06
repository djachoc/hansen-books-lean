<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — notation.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Definition); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Definition (notation: Notation)

**Depends on:** none

**Statement.**
Real numbers (elements of the real line $\mathbb{R}$, also called **scalars**) are written using lower case italics such as $x$.

Vectors (elements of $\mathbb{R}^{k}$) are typically written by lower case italics such as $x$, and sometimes using lower case bold italics such as $\boldsymbol{x}$ (for matrix algebra expressions), For example, we write

$$
x=\left(\begin{array}{c}
x_{1} \\
x_{2} \\
\vdots \\
x_{k}
\end{array}\right) .
$$

Vectors by default are written as column vectors. The **transpose** of $x$ is the row vector

$$
x^{\prime}=\left(\begin{array}{llll}
x_{1} & x_{2} & \cdots & x_{m}
\end{array}\right) .
$$

There is diversity between fields concerning the choice of notation for the transpose. The notation $x^{\prime}$ is the most common in econometrics. In statistics and mathematics the notation $x^{\top}$ is typically used, or occassionally $x^{t}$.

Matrices are written using upper case bold italics. For example

$$
\boldsymbol{A}=\left[\begin{array}{ll}
a_{11} & a_{12} \\
a_{21} & a_{22}
\end{array}\right] .
$$

Random variables and vectors are written using upper case italics such as $X$.

We typically use Greek letters such as $\beta, \theta$, and $\sigma^{2}$ to denote parameters of a probability model. Estimators are typically denoted by putting a hat “^”, tilde “~” or bar “-” over the corresponding letter, e.g. $\widehat{\beta}$ and $\widetilde{\beta}$ are estimators of $\beta$.

**Note (printed slip).** The displayed transpose is printed with last component x_m, while the column vector it transposes ends in x_k. Read x_k.

**Note (addendum).** Mathematical completion: Under the default column-vector convention (matching `hansen_2022_probabilitystatistics :: Definition (notation: Notation)`), $x \in \mathbb{R}^{k}$ ($k \ge 1$) is identified with a $k \times 1$ matrix (`Matrix.col` in `Mathlib`), $x^{\prime}$ with a $1 \times k$ row matrix (`Matrix.row`), and $1 \times 1$ matrices with scalars in $\mathbb{R}$, so $x^{\prime}y = \sum_{j=1}^{k}x_{j}y_{j} \in \mathbb{R}$ (`dotProduct`) is the Euclidean inner product and $xy^{\prime} \in \mathbb{R}^{k \times k}$ is the rank-one outer product. Crucially for matrix calculus and delta-method formulas across the volume, for scalar $g : \mathbb{R}^{k} \to \mathbb{R}$ the gradient $\frac{\partial}{\partial\beta}g(\beta) \in \mathbb{R}^{k \times 1}$ is a column vector and $\frac{\partial}{\partial\beta^{\prime}}g(\beta) = \bigl(\frac{\partial}{\partial\beta}g(\beta)\bigr)^{\prime} \in \mathbb{R}^{1 \times k}$ (`Definition (A.20 vector derivative)`), whereas for vector-valued $g : \mathbb{R}^{k} \to \mathbb{R}^{q}$ Hansen defines $\boldsymbol{G}(\beta) = \frac{\partial}{\partial\beta}g(\beta)^{\prime} \in \mathbb{R}^{k \times q}$ (`Theorem A.6`; `Theorem 6.8`), which is the transpose of the standard $q \times k$ Fréchet Jacobian $Dg(\beta) = \frac{\partial}{\partial\beta^{\prime}}g(\beta)$ (`fderiv ℝ g β` in `Mathlib`), so first-order expansions and asymptotic covariances appear in transposed form as $\boldsymbol{G}(\beta)^{\prime}(\widehat{\beta} - \beta)$ and $\boldsymbol{G}^{\prime}\boldsymbol{V}\boldsymbol{G}$. Formalization must also disambiguate overloaded typography by type: lower-case italics ($x$) denote scalars or column vectors, upper-case italics ($X$) denote scalar random variables or $(\mathcal{F}, \mathcal{B}(\mathbb{R}^{k}))$-measurable random vectors $X : \Omega \to \mathbb{R}^{k}$ (while upper-case bold $\boldsymbol{X} \in \mathbb{R}^{n \times k}$ in regression chapters stacks transposed observations $X_{i}^{\prime}$ as rows), prime ($^{\prime}$) denotes both `Matrix.transpose` and univariate differentiation $g^{\prime}(u)$, and estimators $\widehat{\beta}, \widetilde{\beta}$ are Borel-measurable maps of the sample (defined on the event where sample design matrices are nonsingular whenever matrix inversion is invoked).

**Note.** Source passage: Notation/Notation.md, lines 3-37; manuscript p. xxi.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (notation: Common Symbols)

**Depends on:** none

**Statement.**
|  |  |
| :--- | :--- |
| $a$ | scalar |
| $a$ or $\boldsymbol{a}$ | vector |
| $\boldsymbol{A}$ | matrix |
| $X$ | random variable or vector |
| $\mathbb{R}$ | real line |
| $\mathbb{R}_{+}$ | positive real line |
| $\mathbb{R}^{k}$ | Euclidean $k$ space |
| $\mathbb{P}[A]$ | probability |
| $\mathbb{P}[A \mid B]$ | conditional probability |
| $F(x)$ | cumulative distribution function |
| $f(x)$ | probability density function |
| $\mathbb{E}[X]$ | mathematical expectation |
| $\mathbb{E}[Y \mid X=x], \mathbb{E}[Y \mid X]$ | conditional expectation |
| $\operatorname{var}[X]$ | variance or covariance matrix |
| $\operatorname{var}[Y \mid X=x], \operatorname{var}[Y \mid X]$ | conditional variance |
| $\operatorname{cov}(X, Y)$ | covariance |
| $\mathscr{P}[Y \mid X=x], \mathscr{P}[Y \mid X]$ | best linear predictor |
| $\operatorname{corr}(X, Y)$ | correlation |
| $\bar{X}$ | sample mean |
| $\widehat{\sigma}^{2}$ | sample variance |
| $s^{2}$ | biased-corrected sample variance |
| $\widehat{\theta}$ | estimator |
| $s(\widehat{\theta})$ | standard error of estimator |
| $\lim\limits_{n \rightarrow \infty}$ | limit |
| $\operatorname*{plim}\limits_{n \rightarrow \infty}$ | probability limit |
| $\longrightarrow$ | convergence |
| $\underset{p}{\longrightarrow}$ | convergence in probability |
| $\underset{d}{\longrightarrow}$ | convergence in distribution |
| $L_{n}(\theta)$ | likelihood function |
| $\ell_{n}(\theta)$ | log-likelihood function |
| $\mathscr{I}_{\theta}$ | information matrix |
| N(0, 1) | standard normal distribution |
| $\mathrm{N}\left(\mu, \sigma^{2}\right)$ | normal distribution with mean $\mu$ and variance $\sigma^{2}$ |
| $\chi_{k}^{2}$ | chi-square distribution with $k$ degrees of freedom |
| $\boldsymbol{I}_{n}$ | $n \times n$ identity matrix |
| $\mathbf{1}_{n}$ | $n \times 1$ vector of ones |
| $\operatorname{tr} \boldsymbol{A}$ | trace |
| $\boldsymbol{a}^{\prime}$ or $\boldsymbol{A}^{\prime}$ | vector or matrix transpose |
| $\boldsymbol{A}^{-1}$ | matrix inverse |
| $\boldsymbol{A}>0$ | positive definite |
| $\boldsymbol{A} \geq 0$ | positive semi-definite |
| $\lVert\boldsymbol{a}\rVert$ | Euclidean norm |
| $\lVert\boldsymbol{A}\rVert$ | matrix norm |
| $\stackrel{\text { def }}{=}$ | definitional equality |
| $\mathbb{1}\{a\}$ | indicator function (1 if $a$ is true, else 0) |
| $\simeq$ | approximate equality |
| $\sim$ | is distributed as |
| $\log (x)$ | natural logarithm |
| $\exp (x)$ | exponential function |
| $\displaystyle\sum_{i=1}^{n}$ | summation from $i=1$ to $n$ |

**Note (addendum).** Mathematical completion: Precision and well-posedness conventions for Lean 4 / `Mathlib` formalization (extending `hansen_2022_probabilitystatistics :: Definition (notation: Common Symbols)`): (1) *Conditioning, moments, and best linear predictor*: For $\mathbb{E}\|Y\| < \infty$, $\mathbb{E}[Y \mid X]$ is a $\sigma(X)$-measurable random variable/vector defined $\mathbb{P}$-a.s., whereas $m(x) = \mathbb{E}[Y \mid X = x]$ is a Borel-measurable regression function defined $\mathbb{P}_{X}$-a.e. with $m(X) = \mathbb{E}[Y \mid X]$ $\mathbb{P}$-a.s.; for $\mathbb{E}\|X\|^{2}, \mathbb{E}\|Y\|^{2} < \infty$, $\operatorname{var}[X] = \mathbb{E}[(X - \mathbb{E}[X])(X - \mathbb{E}[X])^{\prime}]$ (and $\operatorname{var}[Y \mid X]$) is symmetric positive semi-definite and $\operatorname{cov}(X, Y) = \mathbb{E}[(X - \mathbb{E}[X])(Y - \mathbb{E}[Y])^{\prime}]$. For scalar $Y$ and $X \in \mathbb{R}^{k}$ with $\mathbb{E}[Y^{2}] < \infty$ and $\mathbb{E}\|X\|^{2} < \infty$, the best linear predictor $\mathscr{P}[Y \mid X] = X^{\prime}\beta$ (pointwise $\mathscr{P}[Y \mid X = x] = x^{\prime}\beta$) minimizes $\mathbb{E}[(Y - X^{\prime}b)^{2}]$ over $b \in \mathbb{R}^{k}$ (`Definition 2.5`); the normal equations $\mathbb{E}[XX^{\prime}]\beta = \mathbb{E}[XY]$ always determine the $L^{2}(\mathbb{P})$ orthogonal projection $X^{\prime}\beta$ uniquely $\mathbb{P}$-a.s., while uniqueness of the coefficient vector $\beta = (\mathbb{E}[XX^{\prime}])^{-1}\mathbb{E}[XY]$ requires $\mathbb{E}[XX^{\prime}] > 0$ (`Assumption 2.1`). (2) *Matrix norms, Loewner order, and ones vector*: $\mathbf{1}_{n} = (1, \dots, 1)^{\prime} \in \mathbb{R}^{n}$ satisfies $\mathbf{1}_{n}^{\prime}\mathbf{1}_{n} = n$, so for sample matrix $\boldsymbol{X} \in \mathbb{R}^{n \times k}$ ($n \ge 1$) the sample mean is $\bar{X} = n^{-1}\boldsymbol{X}^{\prime}\mathbf{1}_{n}$ (while bias-corrected $s^{2}$ requires $n \ge 2$). The inequalities $\boldsymbol{A} > 0$ and $\boldsymbol{A} \geq 0$ denote the Loewner partial order (not entrywise inequalities) on real symmetric matrices $\boldsymbol{A}^{\prime} = \boldsymbol{A} \in \mathbb{R}^{k \times k}$, meaning $x^{\prime}\boldsymbol{A}x > 0$ for all $x \in \mathbb{R}^{k} \setminus \{0\}$ (`Matrix.PosDef`, implying $\det\boldsymbol{A} > 0$ and invertibility $\boldsymbol{A}^{-1}$) and $x^{\prime}\boldsymbol{A}x \ge 0$ for all $x \in \mathbb{R}^{k}$ (`Matrix.PosSemidef`), whereas shorthand such as $\Omega < \infty$ denotes entrywise finiteness. Vector norm $\lVert\boldsymbol{a}\rVert = (\boldsymbol{a}^{\prime}\boldsymbol{a})^{1/2}$ is the $\ell_{2}$ norm (`EuclideanSpace ℝ (Fin k)` rather than `Mathlib`'s default `Pi` sup-norm), and unsubscripted matrix norm $\lVert\boldsymbol{A}\rVert = \sigma_{\max}(\boldsymbol{A}) = (\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{1/2} = \sup_{\lVert x\rVert = 1}\lVert\boldsymbol{A}x\rVert$ is the induced spectral ($\ell_{2}$-operator) norm (`Definition (A.23 spectral norm)`), distinguished from the Frobenius norm $\lVert\boldsymbol{A}\rVert_{F} = (\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{1/2}$ (`Definition (A.23 Frobenius norm)`), with $\lVert\boldsymbol{A}\rVert \le \lVert\boldsymbol{A}\rVert_{F} \le \sqrt{\operatorname{rank}(\boldsymbol{A})}\,\lVert\boldsymbol{A}\rVert$. (3) *Asymptotic limits, stochastic orders, and domain guards*: $Z_{n} \underset{p}{\longrightarrow} Z$ (`Definition 6.1`) means $\mathbb{P}[\lVert Z_{n} - Z\rVert > \delta] \to 0$ for all $\delta > 0$ (making $\operatorname*{plim}_{n\to\infty} Z_{n}$ unique $\mathbb{P}$-a.s., or unique in $\mathbb{R}^{k}$ when deterministic), whereas $Z_{n} \underset{d}{\longrightarrow} Z$ (`Definition 6.2`) is weak convergence of laws $\mathbb{P}_{Z_{n}} \Rightarrow \mathbb{P}_{Z}$ on $(\mathbb{R}^{k}, \mathcal{B}(\mathbb{R}^{k}))$; in later chapters, $Z_{n} = o_{p}(a_{n})$ and $Z_{n} = O_{p}(a_{n})$ for deterministic $a_{n} > 0$ (`Definition (6.7 little o in probability)`, `Definition (6.7 big O in probability)`) mean $\lVert a_{n}^{-1}Z_{n}\rVert \underset{p}{\longrightarrow} 0$ and $\lim_{M \to \infty}\limsup_{n \to \infty}\mathbb{P}[\lVert a_{n}^{-1}Z_{n}\rVert > M] = 0$. Finally, $\mathbb{R}_{+}$ requires checking $0$-inclusion ($(0, \infty)$ vs $[0, \infty)$) at each use, $\log(x)$ restricts to $x > 0$ (unlike `Mathlib`'s totalized `Real.log`), $\mathbb{P}[A \mid B]$ requires $\mathbb{P}[B] > 0$, $\mathrm{N}(\mu, \boldsymbol{\Sigma})$ permits singular symmetric $\boldsymbol{\Sigma} \geq 0$ as a Gaussian measure (admitting a Lebesgue density iff $\boldsymbol{\Sigma} > 0$), and $\mathbb{1}\{a\} \in \{0, 1\}$ applies to measurable events or decidable predicates.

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
| $\gamma, \Gamma$ | gamma | g |
| $\delta, \Delta$ | delta | d |
| $\varepsilon, \epsilon$ | epsilon | e |
| $\zeta$ | zeta | z |
| $\eta$ | eta | h |
| $\theta, \Theta$ | theta | y |
| $\iota$ | iota | i |
| $\kappa$ | kappa | k |
| $\lambda, \Lambda$ | lambda | l |
| $\mu$ | mu | m |
| $\nu$ | nu | n |
| $\xi, \Xi$ | xi | x |
| $\pi, \Pi$ | pi | p |
| $\rho$ | rho | r |
| $\sigma, \Sigma$ | sigma | s |
| $\tau$ | tau | t |
| $\upsilon$ | upsilon | u |
| $\phi, \Phi$ | phi | f |
| $\chi$ | chi | x |
| $\psi, \Psi$ | psi | c |
| $\omega, \Omega$ | omega | w |

**Note.** Source passage: Notation/Notation.md, lines 96-122; manuscript p. xxiv.
