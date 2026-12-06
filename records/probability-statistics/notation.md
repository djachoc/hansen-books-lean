<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — notation.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Definition); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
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

**Note (addendum).** Mathematical completion: Under the default column-vector convention (Magnus and Neudecker (2019, Section 1.3) and Magnus and Neudecker (2019, Section 1.4); matching `hansen_2022_econometrics :: Definition (notation: Notation)`), a vector $x \in ℝ^{k}$ ($k \ge 1$) is identified with a $k \times 1$ matrix (`Matrix.col` in `Mathlib`; `Definition (A.11 vector)`), its transpose $x^{\prime}$ (`Matrix.transpose`; `Definition (A.11 transpose)`) with a $1 \times k$ row matrix (`Matrix.row`), and ${1 \times 1}$ matrices with scalars in $ℝ$ (`Definition (A.11 matrix)`), so for $x, y \in ℝ^{k}$ the product $x^{\prime}y = \sum _ {j=1}^{k} x _ {j}y _ {j} \in ℝ$ is the Euclidean inner product (`dotProduct`; `Definition (A.11 inner product)`) whereas $xy^{\prime} = [x _ {i}y _ {j}] _ {1 \le i,j \le k} \in ℝ^{k \times k}$ is the rank-at-most-one outer-product matrix (`Matrix.vecMulVec`), with $(𝑨𝑩)^{\prime} = 𝑩^{\prime}𝑨^{\prime}$ for conformable matrices. Crucially for multivariate calculus, delta-method, and Cramér-Rao formulas across the book, for scalar $g : ℝ^{k} \to ℝ$ the gradient $\frac{\partial}{\partial\theta}g(\theta) \in ℝ^{k \times 1}$ is a column vector (`Definition (10.7 likelihood score)`) and $\frac{\partial}{\partial\theta^{\prime}}g(\theta) = \bigl(\frac{\partial}{\partial\theta}g(\theta)\bigr)^{\prime} \in ℝ^{1 \times k}$ (`hansen_2022_econometrics :: Definition (A.20 vector derivative)`), whereas for vector-valued $h : ℝ^{\ell} \to ℝ^{k}$ Hansen defines $𝑯(u) = \frac{\partial}{\partial u}h(u)^{\prime} \in ℝ^{\ell \times k}$ with $(a, j)$ entry $\partial h _ {j}(u)/\partial u _ {a}$ (`Theorem 8.8`, `Theorem 8.9`, `Definition (10.11 transformation Jacobian)`), which is the transpose of the standard $k \times \ell$ Fréchet Jacobian $\mathrm{D}h(u) = \frac{\partial}{\partial u^{\prime}}h(u)$ (`fderiv ℝ h u` in `Mathlib`; Magnus and Neudecker (2019, Definition 9.1)), so first-order expansions and asymptotic covariances take the transposed forms $𝑯(\theta)^{\prime}(\widehat{\theta} - \theta)$ and $𝑯^{\prime}𝑽𝑯$. Formalization must also disambiguate overloaded typography by type: lower-case italics ($x$) denote both scalars in $ℝ$ and column vectors in $ℝ^{k}$, upper-case italics ($X$) denote both scalar random variables and column-valued random vectors (while upper-case bold $𝑨$ denotes deterministic or random matrices), and prime ($^{\prime}$) denotes both `Matrix.transpose` and univariate derivatives $g^{\prime}(x)$ (`Definition A.13`). Measure-theoretically, on an underlying probability space $(\Omega, ℱ, ℙ)$, a random variable or vector $X$ is an $(ℱ, ℬ(ℝ^{k}))$-measurable map $X : \Omega \to ℝ^{k}$, and an estimator $\widehat{\theta}$, $\widetilde{\theta}$, or $\overline{\theta}$ based on $(X _ {1}, \dots, X _ {n})$ is a Borel-measurable map on the sample space taking values in $ℝ^{p}$ (or the parameter space $\Theta \subseteq ℝ^{p}$, extended measurably on finite-sample events where sample moment or Hessian matrices are singular whenever matrix inversion is invoked).

**Note.** Source passage: Notation/Notation.md, lines 3-37; manuscript p. xiii.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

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
| $\pi(x)$ | probability mass function |
| $f(x)$ | probability density function |
| $𝔼[X]$ | mathematical expectation |
| $𝔼[Y \mid X=x], 𝔼[Y \mid X]$ | conditional expectation |
| $\mathop{\mathrm{var}}\nolimits[X]$ | variance, or covariance matrix |
| $\mathop{\mathrm{var}}\nolimits[Y \mid X]$ | conditional variance |
| $\mathop{\mathrm{cov}}\nolimits(X, Y)$ | covariance |
| $\mathop{\mathrm{corr}}\nolimits(X, Y)$ | correlation |
| $\overline{X} _ {n}$ | sample mean |
| $\widehat{\sigma}^{2}$ | sample variance |
| $s^{2}$ | biased-corrected sample variance |
| $\widehat{\theta}$ | estimator |
| $s(\widehat{\theta})$ | standard error of estimator |
| $\lim\limits _ {n \rightarrow \infty}$ | limit |
| $\mathop{\mathrm{plim}}\limits _ {n \rightarrow \infty}$ | probability limit |
| → | convergence |
| $\underset{p}{\longrightarrow}$ | convergence in probability |
| $\underset{d}{\longrightarrow}$ | convergence in distribution |
| $L _ {n}(\theta)$ | likelihood function |
| $\ell _ {n}(\theta)$ | log-likelihood function |
| $ℐ _ {\theta}$ | information matrix |
| N(0, 1) | standard normal distribution |
| $\mathrm{N}\left(\mu, \sigma^{2}\right)$ | normal distribution with mean $\mu$ and variance $\sigma^{2}$ |
| $\chi _ {k}^{2}$ | chi-square distribution with $k$ degrees of freedom |


| &nbsp; | &nbsp; |
| :--- | :--- |
| $𝑰 _ {n}$ | $n \times n$ identity matrix |
| $\mathop{\mathrm{tr}}\nolimits 𝑨$ | trace of matrix $𝑨$ |
| $𝑨^{\prime}$ | vector or matrix transpose |
| $𝑨^{-1}$ | matrix inverse |
| $𝑨\gt0$ | positive definite |
| $𝑨 \geq 0$ | positive semi-definite |
| $\lVert a\mathclose{\Vert}$ | Euclidean norm |
| $\mathbb{1}\lbrace A\rbrace$ | indicator function (1 if $A$ is true, else 0) |
| $\simeq$ | approximate equality |
| $\sim$ | is distributed as |
| $\log (x)$ | natural logarithm |
| $\exp (x)$ | exponential function |
| $\displaystyle\sum _ {i=1}^{n}$ | summation from $i=1$ to $i=n$ |

**Note (addendum).** Mathematical completion: Well-posedness conditions and Lean 4 / `Mathlib` disambiguations for the symbol tables (aligned with `hansen_2022_econometrics :: Definition (notation: Common Symbols)`): (1) *Sets, functions, sums, and indicators*: "positive real line" $ℝ _ {+}$ denotes $(0, \infty)$ (`Set.Ioi (0 : ℝ)`) in logarithmic and scale-parameter contexts (`Theorem A.8`), while boundary inclusion at ${0}$ ($[0, \infty)$, `NNReal`) must be checked at each point of use; $\log(x)$ is the natural logarithm with domain $x \in (0, \infty)$ (`Definition A.11`, unlike `Mathlib`'s totalized `Real.log`, which sets `Real.log 0 = 0` and `Real.log (-x) = Real.log x`, so identities such as $\exp(\log x) = x$ and $\frac{d}{dx}\log x = x^{-1}$ require $x \gt 0$); $\sum _ {i=1}^{n} c _ {i}$ over an empty range ($n = 0$) evaluates to ${0}$ in `Mathlib`'s `Finset.sum`, whereas sample averages $n^{-1}\sum _ {i=1}^{n}$ require $n \ge 1$; $\mathbb{1}\lbrace A\rbrace$ is overloaded both for measurable events $A \in ℱ$ ($\omega \mapsto \mathbb{1} _ {A}(\omega) \in \lbrace0, 1\rbrace$, `Set.indicator A 1`) and for decidable predicates; and $\simeq$ denotes informal heuristic approximation rather than an equivalence relation. (2) *Probability, conditioning, and moments*: $ℙ[A \mid B] = ℙ[A \cap B]/ℙ[B]$ (`Definition 1.4`) requires $A, B \in ℱ$ with $ℙ[B] \gt 0$; $F(x) = ℙ[X \le x]$ (`Definition 2.7`, `Definition 4.2`, componentwise on $ℝ^{k}$) is non-decreasing and right-continuous, $\pi(x) = ℙ[X = x]$ (`Definition 2.3`) sums to ${1}$ over countable support, and a density $f(x) \ge 0$ (`Definition 2.10`, `Definition 4.3`) is a Borel-measurable Radon-Nikodym derivative $dℙ _ {X}/d\lambda^{k}$ when $ℙ _ {X} \ll \lambda^{k}$ (unique only Lebesgue-almost everywhere); $𝔼[X]$ (`Definition 2.23`) requires $𝔼\Vert X\Vert \lt \infty$ (unlike `Mathlib`'s `MeasureTheory.integral`, which defaults to ${0}$ when non-integrable); for $𝔼\Vert Y\Vert \lt \infty$, $𝔼[Y \mid X]$ (`MeasureTheory.condExp`; `Definition (4.15 conditional expectation as a random variable)`) is a $\sigma(X)$-measurable random variable/vector defined $ℙ$-a.s., whereas $m(x) = 𝔼[Y \mid X = x]$ (`Definition 4.14`) is a Borel-measurable regression function defined $ℙ _ {X}$-a.e. satisfying $m(X) = 𝔼[Y \mid X]$ $ℙ$-a.s. (evaluated pointwise via conditional PMF/PDF ratios only where $\pi _ {X}(x) \gt 0$ or $f _ {X}(x) \gt 0$); for $X \in ℝ^{k}, Y \in ℝ^{m}$ with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert Y\Vert^{2} \lt \infty$, Cauchy-Schwarz (`Theorem 4.11`) ensures $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[(X - 𝔼[X])(Y - 𝔼[Y])^{\prime}] \in ℝ^{k \times m}$ is finite and $\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{cov}}\nolimits(X, X) \in ℝ^{k \times k}$ (`Definition 4.21`, as well as $\mathop{\mathrm{var}}\nolimits[Y \mid X]$ in `Definition (4.16 conditional variance as a random variable)`) is symmetric positive semi-definite (a scalar in $[0, \infty)$ when $k = 1$); and scalar $\mathop{\mathrm{corr}}\nolimits(X, Y) = \mathop{\mathrm{cov}}\nolimits(X, Y)/\sqrt{\mathop{\mathrm{var}}\nolimits[X]\mathop{\mathrm{var}}\nolimits[Y]} \in [-1, 1]$ (`Definition 4.13`) additionally requires $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$. (3) *Sample quantities, likelihood, and parametric laws*: $\overline{X} _ {n} = n^{-1}\sum _ {i=1}^{n} X _ {i}$ and $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \overline{X} _ {n})^{2}$ (`Definition (6.7 plug-in variance and standard deviation)`) require $n \ge 1$, while bias-corrected $s^{2} = (n - 1)^{-1}\sum _ {i=1}^{n}(X _ {i} - \overline{X} _ {n})^{2}$ (`Definition (6.13 bias-corrected variance estimator)`) requires $n \ge 2$; $s(\widehat{\theta}) \ge 0$ (`Definition 6.11`) denotes a sample estimator of the standard deviation of scalar $\widehat{\theta}$; $\ell _ {n}(\theta) = \log L _ {n}(\theta) \in ℝ$ requires $L _ {n}(\theta) \gt 0$ (taking $-\infty$ on $\lbrace L _ {n}(\theta) = 0\rbrace$), and single-observation Fisher information $ℐ _ {\theta} = 𝔼[SS^{\prime}] \ge 0$ (`Definition 10.6`) requires square-integrable scores $𝔼\Vert S\Vert^{2} \lt \infty$ (equaling $\mathop{\mathrm{var}}\nolimits[S]$ when $𝔼[S] = 0$ under `Theorem 10.4` and the expected negative Hessian under `Theorem 10.5`, plus requiring $ℐ _ {\theta} \gt 0$ whenever inverted as in `Definition 10.8`); $X \sim D$ asserts equality of laws ($ℙ _ {X} = D$); $\mathrm{N}(\mu, \sigma^{2})$ (`Definition 5.1`, `Definition 5.2`) requires $\sigma^{2} \ge 0$ (degenerating to $\delta _ {\mu}$ at $\sigma^{2} = 0$, or symmetric $\boldsymbol{\Sigma} \ge 0$ in multivariate overload $\mathrm{N}(\mu, \boldsymbol{\Sigma})$ of `Definition 5.5`, which admits a Lebesgue density iff $\sigma^{2} \gt 0$ or $\boldsymbol{\Sigma} \gt 0$ by `Theorem 5.13`); and $\chi _ {k}^{2}$ (`Definition 5.3`) requires $k \in ℕ \setminus \lbrace0\rbrace$ (extending via $\mathop{\mathrm{Gamma}}\nolimits(k/2, 1/2)$ to real $k \gt 0$). (4) *Asymptotic limits and deterministic vs stochastic Landau orders*: $a _ {n} \to a$ (`Definition 7.1`) denotes deterministic norm convergence; $X _ {n} \underset{p}{\longrightarrow} X$ (`Definition 7.2`, `Definition (7.9 vector convergence in probability)`) means $\lim _ {n \to \infty}ℙ[\Vert X _ {n} - X\Vert \gt \varepsilon] = 0$ for every ${\varepsilon \gt 0}$ (on a common probability space when $X$ is random, distinct from almost-sure convergence $ℙ[\lim _ {n \to \infty} X _ {n} = X] = 1$ in `Definition 7.5`), so $\mathop{\mathrm{plim}}\nolimits _ {n \to \infty} X _ {n} = X$ is unique $ℙ$-almost surely (unique in $ℝ^{k}$ when deterministic), whereas $X _ {n} \underset{d}{\longrightarrow} X$ (`Definition 8.1`) denotes weak convergence of laws $ℙ _ {X _ {n}} \Rightarrow ℙ _ {X}$ on $(ℝ^{k}, ℬ(ℝ^{k}))$ ($𝔼[g(X _ {n})] \to 𝔼[g(X)]$ for all bounded continuous $g : ℝ^{k} \to ℝ$, equivalently $F _ {X _ {n}}(x) \to F _ {X}(x)$ at every continuity point $x$ of $F _ {X}$ by the Portmanteau lemma, van der Vaart (1998, Lemma 2.2)), needs no common probability space, satisfies $X _ {n} \underset{p}{\longrightarrow} X \implies X _ {n} \underset{d}{\longrightarrow} X$ with converse $X _ {n} \underset{d}{\longrightarrow} c \iff X _ {n} \underset{p}{\longrightarrow} c$ for deterministic $c \in ℝ^{k}$ (`Result (8.2 convergence to a constant)`; van der Vaart (1998, Theorem 2.7)), and for $k \ge 2$ requires joint convergence ($t^{\prime}X _ {n} \underset{d}{\longrightarrow} t^{\prime}X$ for all $t \in ℝ^{k}$ by `Theorem 8.4`) rather than marginal convergence alone. In later chapters (`Definition (8.14 deterministic order symbols)`, `Definition (8.14 little o in probability)`, `Definition (8.14 boundedness in probability)`; `hansen_2022_econometrics :: Definition (6.7 little o in probability)`, `hansen_2022_econometrics :: Definition (6.7 big O in probability)`; van der Vaart (1998, Section 2.2)), deterministic Landau orders for $a _ {n} \gt 0$ mean $x _ {n} = o(a _ {n}) \iff \lim _ {n \to \infty}\Vert x _ {n}\Vert/a _ {n} = 0$ (`Asymptotics.IsLittleO`, division-free $\forall \varepsilon \gt 0,\thinspace \exists N,\thinspace \forall n \ge N,\thinspace \Vert x _ {n}\Vert \le \varepsilon \vert a _ {n}\vert$) and $x _ {n} = O(a _ {n}) \iff \sup _ {n}\Vert x _ {n}\Vert/a _ {n} \lt \infty$ (`Asymptotics.IsBigO`), whereas stochastic Landau orders for random $Z _ {n}$ and deterministic $a _ {n} \gt 0$ mean $Z _ {n} = o _ {p}(a _ {n}) \iff \Vert a _ {n}^{-1}Z _ {n}\Vert \underset{p}{\longrightarrow} 0$ and $Z _ {n} = O _ {p}(a _ {n}) \iff \forall \varepsilon \gt 0,\thinspace \exists M _ {\varepsilon} \lt \infty,\thinspace \limsup _ {n \to \infty}ℙ[\Vert a _ {n}^{-1}Z _ {n}\Vert \gt M _ {\varepsilon}] \le \varepsilon$ (uniform tightness when each $\Vert Z _ {n}\Vert \lt \infty$ $ℙ$-a.s.; van der Vaart (1998, Theorem 2.4)), with $Z _ {n} \underset{d}{\longrightarrow} Z \implies Z _ {n} = O _ {p}(1)$ (`Result (8.14 distributional convergence implies stochastic boundedness)`) and deterministic Taylor remainders $R(h) = o(\Vert h\Vert^{p})$ or $O(\Vert h\Vert^{p})$ as $h \to 0$ transferring to $R(X _ {n}) = o _ {p}(\Vert X _ {n}\Vert^{p})$ or $O _ {p}(\Vert X _ {n}\Vert^{p})$ when $X _ {n} \underset{p}{\longrightarrow} 0$ by van der Vaart (1998, Lemma 2.12). (5) *Matrices, Loewner order, and Euclidean vector/matrix norms*: $\mathop{\mathrm{tr}}\nolimits 𝑨 = \sum _ {i=1}^{n} a _ {ii}$ requires square $𝑨 \in ℝ^{n \times n}$; $𝑨^{-1}$ requires square nonsingular $𝑨$ ($\det 𝑨 \ne 0$); $𝑨 \gt 0$ and $𝑨 \geq 0$ (`Definition (A.11 positive semi-definite matrix)`, `Definition (A.11 positive definite matrix and matrix ordering)`) denote the Loewner partial order (Horn and Johnson (2012, Definition 7.7.1), not entrywise inequalities and not a total order for $k \ge 2$) restricted to real *symmetric* matrices $𝑨^{\prime} = 𝑨 \in ℝ^{k \times k}$ (since skew-symmetric parts satisfy $x^{\prime}(𝑴 - 𝑴^{\prime})x = 0$ by Magnus and Neudecker (2019, Theorem 1.2)), meaning $x^{\prime}𝑨x \gt 0$ for all $x \in ℝ^{k} \setminus \lbrace0\rbrace$ (`Matrix.PosDef`, implying $\det 𝑨 \gt 0$ and $𝑨^{-1} \gt 0$ by `Result (A.11 positive definite matrix properties)` and Horn and Johnson (2012, Corollary 7.1.7), with $𝑨 \ge 𝑩 \gt 0 \iff 𝑩^{-1} \ge 𝑨^{-1} \gt 0$ by Horn and Johnson (2012, Corollary 7.7.4)) and $x^{\prime}𝑨x \ge 0$ for all $x \in ℝ^{k}$ (`Matrix.PosSemidef`). Finally, $\lVert a\mathclose{\Vert} = (a^{\prime}a)^{1/2} = (\sum _ {j=1}^{k} a _ {j}^{2})^{1/2}$ (`Definition (4.18 Euclidean norm)`) is the Euclidean $\ell _ {2}$ vector norm on $ℝ^{k}$ (`EuclideanSpace ℝ (Fin k)` in `Mathlib`, Horn and Johnson (2012, Definition 5.1.1) and Horn and Johnson (2012, Section 5.2), rather than `Mathlib`'s default `Pi` $\ell _ {\infty}$ sup-norm, with $\lVert a\mathclose{\Vert} _ {\infty} \le \lVert a\mathclose{\Vert} \le \sqrt{k}\thinspace\lVert a\mathclose{\Vert} _ {\infty}$); when norms or continuity limits are applied to matrices $𝑨 \in ℝ^{m \times k}$ (and in `hansen_2022_econometrics :: Definition (A.23 spectral norm)` vs `hansen_2022_econometrics :: Definition (A.23 Frobenius norm)`), the induced spectral ($\ell _ {2}$-operator) norm $\lVert 𝑨\mathclose{\Vert} = \sigma _ {\max}(𝑨) = (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2} = \sup _ {\lVert x\mathclose{\Vert} = 1}\lVert 𝑨x\mathclose{\Vert}$ (Horn and Johnson (2012, Definition 5.6.1) and Horn and Johnson (2012, Example 5.6.6)) and the Frobenius (Euclidean matrix) norm $\lVert 𝑨\mathclose{\Vert} _ {F} = (\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨))^{1/2} = (\sum _ {i=1}^{m}\sum _ {j=1}^{k} a _ {ij}^{2})^{1/2}$ (Magnus and Neudecker (2019, Section 1.10)) are both submultiplicative and satisfy $\lVert 𝑨x\mathclose{\Vert} \le \lVert 𝑨\mathclose{\Vert}\thinspace\lVert x\mathclose{\Vert} \le \lVert 𝑨\mathclose{\Vert} _ {F}\lVert x\mathclose{\Vert}$ and $\lVert 𝑨\mathclose{\Vert} \le \lVert 𝑨\mathclose{\Vert} _ {F} \le \sqrt{\mathop{\mathrm{rank}}\nolimits(𝑨)}\thinspace\lVert 𝑨\mathclose{\Vert} \le \sqrt{\min(m, k)}\thinspace\lVert 𝑨\mathclose{\Vert}$ (hence inducing identical convergence topologies at fixed finite dimension by Horn and Johnson (2012, Corollary 5.4.5)).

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
| $π, \Pi$ | pi | p |
| $\rho$ | rho | r |
| ${\sigma, \Sigma}$ | sigma | s |
| $\tau$ | tau | t |
| $\upsilon$ | upsilon | u |
| ${\phi, \Phi}$ | phi | f |
| $\chi$ | chi | x |
| ${\psi, \Psi}$ | psi | c |
| ${\omega, \Omega}$ | omega | w |

**Note.** The Latin Keyboard Equivalent column gives x for both xi and chi. Source passage: Notation/Notation.md, lines 97-123; manuscript p. xvi.
