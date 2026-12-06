<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — notation.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Definition); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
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

**Note (addendum).** Mathematical completion: Under the default column-vector convention (Magnus and Neudecker (2019, Section 1.3) and Magnus and Neudecker (2019, Section 1.4); matching `hansen_2022_econometrics :: Definition (notation: Notation)`), a vector $x \in \mathbb{R}^{k}$ ($k \ge 1$) is identified with a $k \times 1$ matrix (`Matrix.col` in `Mathlib`; `Definition (A.11 vector)`), its transpose $x^{\prime}$ (`Matrix.transpose`; `Definition (A.11 transpose)`) with a $1 \times k$ row matrix (`Matrix.row`), and $1 \times 1$ matrices with scalars in $\mathbb{R}$ (`Definition (A.11 matrix)`), so for $x, y \in \mathbb{R}^{k}$ the product $x^{\prime}y = \sum_{j=1}^{k} x_{j}y_{j} \in \mathbb{R}$ is the Euclidean inner product (`dotProduct`; `Definition (A.11 inner product)`) whereas $xy^{\prime} = [x_{i}y_{j}]_{1 \le i,j \le k} \in \mathbb{R}^{k \times k}$ is the rank-at-most-one outer-product matrix (`Matrix.vecMulVec`), with $(\boldsymbol{AB})^{\prime} = \boldsymbol{B}^{\prime}\boldsymbol{A}^{\prime}$ for conformable matrices. Crucially for multivariate calculus, delta-method, and Cramér-Rao formulas across the book, for scalar $g : \mathbb{R}^{k} \to \mathbb{R}$ the gradient $\frac{\partial}{\partial\theta}g(\theta) \in \mathbb{R}^{k \times 1}$ is a column vector (`Definition (10.7 likelihood score)`) and $\frac{\partial}{\partial\theta^{\prime}}g(\theta) = \bigl(\frac{\partial}{\partial\theta}g(\theta)\bigr)^{\prime} \in \mathbb{R}^{1 \times k}$ (`hansen_2022_econometrics :: Definition (A.20 vector derivative)`), whereas for vector-valued $h : \mathbb{R}^{\ell} \to \mathbb{R}^{k}$ Hansen defines $\boldsymbol{H}(u) = \frac{\partial}{\partial u}h(u)^{\prime} \in \mathbb{R}^{\ell \times k}$ with $(a, j)$ entry $\partial h_{j}(u)/\partial u_{a}$ (`Theorem 8.8`, `Theorem 8.9`, `Definition (10.11 transformation Jacobian)`), which is the transpose of the standard $k \times \ell$ Fréchet Jacobian $\mathrm{D}h(u) = \frac{\partial}{\partial u^{\prime}}h(u)$ (`fderiv ℝ h u` in `Mathlib`; Magnus and Neudecker (2019, Definition 9.1)), so first-order expansions and asymptotic covariances take the transposed forms $\boldsymbol{H}(\theta)^{\prime}(\widehat{\theta} - \theta)$ and $\boldsymbol{H}^{\prime}\boldsymbol{V}\boldsymbol{H}$. Formalization must also disambiguate overloaded typography by type: lower-case italics ($x$) denote both scalars in $\mathbb{R}$ and column vectors in $\mathbb{R}^{k}$, upper-case italics ($X$) denote both scalar random variables and column-valued random vectors (while upper-case bold $\boldsymbol{A}$ denotes deterministic or random matrices), and prime ($^{\prime}$) denotes both `Matrix.transpose` and univariate derivatives $g^{\prime}(x)$ (`Definition A.13`). Measure-theoretically, on an underlying probability space $(\Omega, \mathcal{F}, \mathbb{P})$, a random variable or vector $X$ is an $(\mathcal{F}, \mathcal{B}(\mathbb{R}^{k}))$-measurable map $X : \Omega \to \mathbb{R}^{k}$, and an estimator $\widehat{\theta}$, $\widetilde{\theta}$, or $\overline{\theta}$ based on $(X_{1}, \dots, X_{n})$ is a Borel-measurable map on the sample space taking values in $\mathbb{R}^{p}$ (or the parameter space $\Theta \subseteq \mathbb{R}^{p}$, extended measurably on finite-sample events where sample moment or Hessian matrices are singular whenever matrix inversion is invoked).

**Note.** Source passage: Notation/Notation.md, lines 3-37; manuscript p. xiii.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (notation: Common Symbols)

**Depends on:** none

**Statement.**
| | |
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
| $\pi(x)$ | probability mass function |
| $f(x)$ | probability density function |
| $\mathbb{E}[X]$ | mathematical expectation |
| $\mathbb{E}[Y \mid X=x], \mathbb{E}[Y \mid X]$ | conditional expectation |
| $\operatorname{var}[X]$ | variance, or covariance matrix |
| $\operatorname{var}[Y \mid X]$ | conditional variance |
| $\operatorname{cov}(X, Y)$ | covariance |
| $\operatorname{corr}(X, Y)$ | correlation |
| $\overline{X}_{n}$ | sample mean |
| $\widehat{\sigma}^{2}$ | sample variance |
| $s^{2}$ | biased-corrected sample variance |
| $\widehat{\theta}$ | estimator |
| $s(\widehat{\theta})$ | standard error of estimator |
| $\lim\limits_{n \rightarrow \infty}$ | limit |
| $\mathop{\mathrm{plim}}\limits_{n \rightarrow \infty}$ | probability limit |
| → | convergence |
| $\underset{p}{\longrightarrow}$ | convergence in probability |
| $\underset{d}{\longrightarrow}$ | convergence in distribution |
| $L_{n}(\theta)$ | likelihood function |
| $\ell_{n}(\theta)$ | log-likelihood function |
| $\mathscr{I}_{\theta}$ | information matrix |
| N(0, 1) | standard normal distribution |
| $\mathrm{N}\left(\mu, \sigma^{2}\right)$ | normal distribution with mean $\mu$ and variance $\sigma^{2}$ |
| $\chi_{k}^{2}$ | chi-square distribution with $k$ degrees of freedom |


| | |
| :--- | :--- |
| $\boldsymbol{I}_{n}$ | $n \times n$ identity matrix |
| $\operatorname{tr} \boldsymbol{A}$ | trace of matrix $\boldsymbol{A}$ |
| $\boldsymbol{A}^{\prime}$ | vector or matrix transpose |
| $\boldsymbol{A}^{-1}$ | matrix inverse |
| $\boldsymbol{A}>0$ | positive definite |
| $\boldsymbol{A} \geq 0$ | positive semi-definite |
| $\lVert a\rVert$ | Euclidean norm |
| $\mathbb{1}\{A\}$ | indicator function (1 if $A$ is true, else 0) |
| $\simeq$ | approximate equality |
| $\sim$ | is distributed as |
| $\log (x)$ | natural logarithm |
| $\exp (x)$ | exponential function |
| $\displaystyle\sum_{i=1}^{n}$ | summation from $i=1$ to $i=n$ |

**Note (addendum).** Mathematical completion: Well-posedness conditions and Lean 4 / `Mathlib` disambiguations for the symbol tables (aligned with `hansen_2022_econometrics :: Definition (notation: Common Symbols)`): (1) *Sets, functions, sums, and indicators*: "positive real line" $\mathbb{R}_{+}$ denotes $(0, \infty)$ (`Set.Ioi (0 : ℝ)`) in logarithmic and scale-parameter contexts (`Theorem A.8`), while boundary inclusion at $0$ ($[0, \infty)$, `NNReal`) must be checked at each point of use; $\log(x)$ is the natural logarithm with domain $x \in (0, \infty)$ (`Definition A.11`, unlike `Mathlib`'s totalized `Real.log`, which sets `Real.log 0 = 0` and `Real.log (-x) = Real.log x`, so identities such as $\exp(\log x) = x$ and $\frac{d}{dx}\log x = x^{-1}$ require $x > 0$); $\sum_{i=1}^{n} c_{i}$ over an empty range ($n = 0$) evaluates to $0$ in `Mathlib`'s `Finset.sum`, whereas sample averages $n^{-1}\sum_{i=1}^{n}$ require $n \ge 1$; $\mathbb{1}\{A\}$ is overloaded both for measurable events $A \in \mathcal{F}$ ($\omega \mapsto \mathbb{1}_{A}(\omega) \in \{0, 1\}$, `Set.indicator A 1`) and for decidable predicates; and $\simeq$ denotes informal heuristic approximation rather than an equivalence relation. (2) *Probability, conditioning, and moments*: $\mathbb{P}[A \mid B] = \mathbb{P}[A \cap B]/\mathbb{P}[B]$ (`Definition 1.4`) requires $A, B \in \mathcal{F}$ with $\mathbb{P}[B] > 0$; $F(x) = \mathbb{P}[X \le x]$ (`Definition 2.7`, `Definition 4.2`, componentwise on $\mathbb{R}^{k}$) is non-decreasing and right-continuous, $\pi(x) = \mathbb{P}[X = x]$ (`Definition 2.3`) sums to $1$ over countable support, and a density $f(x) \ge 0$ (`Definition 2.10`, `Definition 4.3`) is a Borel-measurable Radon-Nikodym derivative $d\mathbb{P}_{X}/d\lambda^{k}$ when $\mathbb{P}_{X} \ll \lambda^{k}$ (unique only Lebesgue-almost everywhere); $\mathbb{E}[X]$ (`Definition 2.23`) requires $\mathbb{E}\|X\| < \infty$ (unlike `Mathlib`'s `MeasureTheory.integral`, which defaults to $0$ when non-integrable); for $\mathbb{E}\|Y\| < \infty$, $\mathbb{E}[Y \mid X]$ (`MeasureTheory.condExp`; `Definition (4.15 conditional expectation as a random variable)`) is a $\sigma(X)$-measurable random variable/vector defined $\mathbb{P}$-a.s., whereas $m(x) = \mathbb{E}[Y \mid X = x]$ (`Definition 4.14`) is a Borel-measurable regression function defined $\mathbb{P}_{X}$-a.e. satisfying $m(X) = \mathbb{E}[Y \mid X]$ $\mathbb{P}$-a.s. (evaluated pointwise via conditional PMF/PDF ratios only where $\pi_{X}(x) > 0$ or $f_{X}(x) > 0$); for $X \in \mathbb{R}^{k}, Y \in \mathbb{R}^{m}$ with $\mathbb{E}\|X\|^{2} < \infty$ and $\mathbb{E}\|Y\|^{2} < \infty$, Cauchy-Schwarz (`Theorem 4.11`) ensures $\operatorname{cov}(X, Y) = \mathbb{E}[(X - \mathbb{E}[X])(Y - \mathbb{E}[Y])^{\prime}] \in \mathbb{R}^{k \times m}$ is finite and $\operatorname{var}[X] = \operatorname{cov}(X, X) \in \mathbb{R}^{k \times k}$ (`Definition 4.21`, as well as $\operatorname{var}[Y \mid X]$ in `Definition (4.16 conditional variance as a random variable)`) is symmetric positive semi-definite (a scalar in $[0, \infty)$ when $k = 1$); and scalar $\operatorname{corr}(X, Y) = \operatorname{cov}(X, Y)/\sqrt{\operatorname{var}[X]\operatorname{var}[Y]} \in [-1, 1]$ (`Definition 4.13`) additionally requires $\operatorname{var}[X] > 0$ and $\operatorname{var}[Y] > 0$. (3) *Sample quantities, likelihood, and parametric laws*: $\overline{X}_{n} = n^{-1}\sum_{i=1}^{n} X_{i}$ and $\widehat{\sigma}^{2} = n^{-1}\sum_{i=1}^{n}(X_{i} - \overline{X}_{n})^{2}$ (`Definition (6.7 plug-in variance and standard deviation)`) require $n \ge 1$, while bias-corrected $s^{2} = (n - 1)^{-1}\sum_{i=1}^{n}(X_{i} - \overline{X}_{n})^{2}$ (`Definition (6.13 bias-corrected variance estimator)`) requires $n \ge 2$; $s(\widehat{\theta}) \ge 0$ (`Definition 6.11`) denotes a sample estimator of the standard deviation of scalar $\widehat{\theta}$; $\ell_{n}(\theta) = \log L_{n}(\theta) \in \mathbb{R}$ requires $L_{n}(\theta) > 0$ (taking $-\infty$ on $\{L_{n}(\theta) = 0\}$), and single-observation Fisher information $\mathscr{I}_{\theta} = \mathbb{E}[SS^{\prime}] \ge 0$ (`Definition 10.6`) requires square-integrable scores $\mathbb{E}\|S\|^{2} < \infty$ (equaling $\operatorname{var}[S]$ when $\mathbb{E}[S] = 0$ under `Theorem 10.4` and the expected negative Hessian under `Theorem 10.5`, plus requiring $\mathscr{I}_{\theta} > 0$ whenever inverted as in `Definition 10.8`); $X \sim D$ asserts equality of laws ($\mathbb{P}_{X} = D$); $\mathrm{N}(\mu, \sigma^{2})$ (`Definition 5.1`, `Definition 5.2`) requires $\sigma^{2} \ge 0$ (degenerating to $\delta_{\mu}$ at $\sigma^{2} = 0$, or symmetric $\boldsymbol{\Sigma} \ge 0$ in multivariate overload $\mathrm{N}(\mu, \boldsymbol{\Sigma})$ of `Definition 5.5`, which admits a Lebesgue density iff $\sigma^{2} > 0$ or $\boldsymbol{\Sigma} > 0$ by `Theorem 5.13`); and $\chi_{k}^{2}$ (`Definition 5.3`) requires $k \in \mathbb{N} \setminus \{0\}$ (extending via $\operatorname{Gamma}(k/2, 1/2)$ to real $k > 0$). (4) *Asymptotic limits and deterministic vs stochastic Landau orders*: $a_{n} \to a$ (`Definition 7.1`) denotes deterministic norm convergence; $X_{n} \underset{p}{\longrightarrow} X$ (`Definition 7.2`, `Definition (7.9 vector convergence in probability)`) means $\lim_{n \to \infty}\mathbb{P}[\|X_{n} - X\| > \varepsilon] = 0$ for every $\varepsilon > 0$ (on a common probability space when $X$ is random, distinct from almost-sure convergence $\mathbb{P}[\lim_{n \to \infty} X_{n} = X] = 1$ in `Definition 7.5`), so $\operatorname{plim}_{n \to \infty} X_{n} = X$ is unique $\mathbb{P}$-almost surely (unique in $\mathbb{R}^{k}$ when deterministic), whereas $X_{n} \underset{d}{\longrightarrow} X$ (`Definition 8.1`) denotes weak convergence of laws $\mathbb{P}_{X_{n}} \Rightarrow \mathbb{P}_{X}$ on $(\mathbb{R}^{k}, \mathcal{B}(\mathbb{R}^{k}))$ ($\mathbb{E}[g(X_{n})] \to \mathbb{E}[g(X)]$ for all bounded continuous $g : \mathbb{R}^{k} \to \mathbb{R}$, equivalently $F_{X_{n}}(x) \to F_{X}(x)$ at every continuity point $x$ of $F_{X}$ by the Portmanteau lemma, van der Vaart (1998, Lemma 2.2)), needs no common probability space, satisfies $X_{n} \underset{p}{\longrightarrow} X \implies X_{n} \underset{d}{\longrightarrow} X$ with converse $X_{n} \underset{d}{\longrightarrow} c \iff X_{n} \underset{p}{\longrightarrow} c$ for deterministic $c \in \mathbb{R}^{k}$ (`Result (8.2 convergence to a constant)`; van der Vaart (1998, Theorem 2.7)), and for $k \ge 2$ requires joint convergence ($t^{\prime}X_{n} \underset{d}{\longrightarrow} t^{\prime}X$ for all $t \in \mathbb{R}^{k}$ by `Theorem 8.4`) rather than marginal convergence alone. In later chapters (`Definition (8.14 deterministic order symbols)`, `Definition (8.14 little o in probability)`, `Definition (8.14 boundedness in probability)`; `hansen_2022_econometrics :: Definition (6.7 little o in probability)`, `hansen_2022_econometrics :: Definition (6.7 big O in probability)`; van der Vaart (1998, Section 2.2)), deterministic Landau orders for $a_{n} > 0$ mean $x_{n} = o(a_{n}) \iff \lim_{n \to \infty}\|x_{n}\|/a_{n} = 0$ (`Asymptotics.IsLittleO`, division-free $\forall \varepsilon > 0,\, \exists N,\, \forall n \ge N,\, \|x_{n}\| \le \varepsilon |a_{n}|$) and $x_{n} = O(a_{n}) \iff \sup_{n}\|x_{n}\|/a_{n} < \infty$ (`Asymptotics.IsBigO`), whereas stochastic Landau orders for random $Z_{n}$ and deterministic $a_{n} > 0$ mean $Z_{n} = o_{p}(a_{n}) \iff \|a_{n}^{-1}Z_{n}\| \underset{p}{\longrightarrow} 0$ and $Z_{n} = O_{p}(a_{n}) \iff \forall \varepsilon > 0,\, \exists M_{\varepsilon} < \infty,\, \limsup_{n \to \infty}\mathbb{P}[\|a_{n}^{-1}Z_{n}\| > M_{\varepsilon}] \le \varepsilon$ (uniform tightness when each $\|Z_{n}\| < \infty$ $\mathbb{P}$-a.s.; van der Vaart (1998, Theorem 2.4)), with $Z_{n} \underset{d}{\longrightarrow} Z \implies Z_{n} = O_{p}(1)$ (`Result (8.14 distributional convergence implies stochastic boundedness)`) and deterministic Taylor remainders $R(h) = o(\|h\|^{p})$ or $O(\|h\|^{p})$ as $h \to 0$ transferring to $R(X_{n}) = o_{p}(\|X_{n}\|^{p})$ or $O_{p}(\|X_{n}\|^{p})$ when $X_{n} \underset{p}{\longrightarrow} 0$ by van der Vaart (1998, Lemma 2.12). (5) *Matrices, Loewner order, and Euclidean vector/matrix norms*: $\operatorname{tr}\boldsymbol{A} = \sum_{i=1}^{n} a_{ii}$ requires square $\boldsymbol{A} \in \mathbb{R}^{n \times n}$; $\boldsymbol{A}^{-1}$ requires square nonsingular $\boldsymbol{A}$ ($\det\boldsymbol{A} \ne 0$); $\boldsymbol{A} > 0$ and $\boldsymbol{A} \geq 0$ (`Definition (A.11 positive semi-definite matrix)`, `Definition (A.11 positive definite matrix and matrix ordering)`) denote the Loewner partial order (Horn and Johnson (2012, Definition 7.7.1), not entrywise inequalities and not a total order for $k \ge 2$) restricted to real *symmetric* matrices $\boldsymbol{A}^{\prime} = \boldsymbol{A} \in \mathbb{R}^{k \times k}$ (since skew-symmetric parts satisfy $x^{\prime}(\boldsymbol{M} - \boldsymbol{M}^{\prime})x = 0$ by Magnus and Neudecker (2019, Theorem 1.2)), meaning $x^{\prime}\boldsymbol{A}x > 0$ for all $x \in \mathbb{R}^{k} \setminus \{0\}$ (`Matrix.PosDef`, implying $\det\boldsymbol{A} > 0$ and $\boldsymbol{A}^{-1} > 0$ by `Result (A.11 positive definite matrix properties)` and Horn and Johnson (2012, Corollary 7.1.7), with $\boldsymbol{A} \ge \boldsymbol{B} > 0 \iff \boldsymbol{B}^{-1} \ge \boldsymbol{A}^{-1} > 0$ by Horn and Johnson (2012, Corollary 7.7.4)) and $x^{\prime}\boldsymbol{A}x \ge 0$ for all $x \in \mathbb{R}^{k}$ (`Matrix.PosSemidef`). Finally, $\lVert a\rVert = (a^{\prime}a)^{1/2} = (\sum_{j=1}^{k} a_{j}^{2})^{1/2}$ (`Definition (4.18 Euclidean norm)`) is the Euclidean $\ell_{2}$ vector norm on $\mathbb{R}^{k}$ (`EuclideanSpace ℝ (Fin k)` in `Mathlib`, Horn and Johnson (2012, Definition 5.1.1) and Horn and Johnson (2012, Section 5.2), rather than `Mathlib`'s default `Pi` $\ell_{\infty}$ sup-norm, with $\lVert a\rVert_{\infty} \le \lVert a\rVert \le \sqrt{k}\,\lVert a\rVert_{\infty}$); when norms or continuity limits are applied to matrices $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ (and in `hansen_2022_econometrics :: Definition (A.23 spectral norm)` vs `hansen_2022_econometrics :: Definition (A.23 Frobenius norm)`), the induced spectral ($\ell_{2}$-operator) norm $\lVert\boldsymbol{A}\rVert = \sigma_{\max}(\boldsymbol{A}) = (\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{1/2} = \sup_{\lVert x\rVert = 1}\lVert\boldsymbol{A}x\rVert$ (Horn and Johnson (2012, Definition 5.6.1) and Horn and Johnson (2012, Example 5.6.6)) and the Frobenius (Euclidean matrix) norm $\lVert\boldsymbol{A}\rVert_{F} = (\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{1/2} = (\sum_{i=1}^{m}\sum_{j=1}^{k} a_{ij}^{2})^{1/2}$ (Magnus and Neudecker (2019, Section 1.10)) are both submultiplicative and satisfy $\lVert\boldsymbol{A}x\rVert \le \lVert\boldsymbol{A}\rVert\,\lVert x\rVert \le \lVert\boldsymbol{A}\rVert_{F}\lVert x\rVert$ and $\lVert\boldsymbol{A}\rVert \le \lVert\boldsymbol{A}\rVert_{F} \le \sqrt{\operatorname{rank}(\boldsymbol{A})}\,\lVert\boldsymbol{A}\rVert \le \sqrt{\min(m, k)}\,\lVert\boldsymbol{A}\rVert$ (hence inducing identical convergence topologies at fixed finite dimension by Horn and Johnson (2012, Corollary 5.4.5)).

**Note.** Source passage: Notation/Notation.md, lines 41-93; manuscript p. xiv-xv.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (notation: Greek Alphabet)

**Depends on:** none

**Statement.**
It is common in economics and econometrics to use Greek characters to augment the Latin alphabet. The following table lists the various Greek characters and their pronunciations in English. The second character, when listed, is upper case (except for $\epsilon$ which is an alternative script for $\varepsilon$.)

| Greek Character | Name | Latin Keyboard Equivalent |
| :---: | :---: | :---: |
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
| $π, \Pi$ | pi | p |
| $\rho$ | rho | r |
| $\sigma, \Sigma$ | sigma | s |
| $\tau$ | tau | t |
| $\upsilon$ | upsilon | u |
| $\phi, \Phi$ | phi | f |
| $\chi$ | chi | x |
| $\psi, \Psi$ | psi | c |
| $\omega, \Omega$ | omega | w |

**Note.** The Latin Keyboard Equivalent column gives x for both xi and chi. Source passage: Notation/Notation.md, lines 97-123; manuscript p. xvi.
