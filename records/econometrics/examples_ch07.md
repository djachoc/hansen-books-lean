<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch07.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 13 entries (13 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (7.2 sequential wage estimates)

**Depends on:** Theorem 7.1

**Statement.**
To illustrate the effect of sample size on the least squares estimator consider the least squares regression

$$
    \log ( \mathit{wage})=\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}^{2}+\beta _ {4}+e .
$$

We use the sample of 24,344 white men from the March 2009 CPS. We randomly sorted the observations and sequentially estimated the model by least squares starting with the first 5 observations and continuing until the full sample is used. The sequence of estimates are displayed in Figure 7.1. You can see how the least squares estimate changes with the sample size. As the number of observations increases it settles down to the full-sample estimate $\widehat{\beta} _ {1}=0.114$.

*[Figure 7.1: image not reproduced; see manuscript p. 164.]*
Figure 7.1: The Least-Squares Estimator as a Function of Sample Size

**Note (addendum).** Mathematical completion: Because the specification includes $k = 4$ regressors ($\mathit{education}$, $\mathit{experience}$, $\mathit{experience}^{2}$, and an intercept), starting sequential estimation at $m = 5 \gt k$ satisfies the necessary sample-size condition $m \ge k$ for $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1:m}) = 4$ (`Assumption 3.1`), though with discrete schooling and experience values small initial subsamples can still exhibit collinearity if fewer than three distinct experience values or two education values appear among the first $m$ draws. Mathematically, stabilization of an entire sequential trajectory $m \mapsto \widehat{\beta} _ {1,m}$ along a single random ordering illustrates almost-sure convergence $\widehat{\beta} _ {m} \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} \beta$ via Kolmogorov's Strong Law of Large Numbers (`hansen_2022_probabilitystatistics :: Theorem 7.12`) combined with continuous mapping on $\lbrace\det\widehat{𝑸} _ {XX,m} \gt 0\rbrace$, which is strictly stronger than $\text{pointwise-in-}m$ convergence in probability (`Theorem 7.1`).

**Note.** Section 7.2 Consistency of Least Squares Estimator. Source passage: Ch_07/Ch_07.md, lines 96-105; manuscript p. 164.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (7.3 Double Pareto errors)

**Depends on:** Theorem 7.3

**Statement.**
We illustrate this problem using a simulation. Let $Y=\beta _ {1} X+\beta _ {2}+e$ where $X$ is $\mathrm{N}(0,1)$ and $e$ is independent of $X$ with the Double Pareto density $f(e)=\frac{\alpha}{2}\vert e\vert^{-\alpha-1},\vert e\vert \geq 1$. If ${\alpha\gt2}$ the error $e$ has zero mean and variance $\alpha /(\alpha-2)$. As $\alpha$ approaches 2, however, its variance diverges to infinity. In this context the normalized least squares slope estimator $\sqrt{n \frac{\alpha-2}{\alpha}}\left(\widehat{\beta} _ {1}-\beta _ {1}\right)$ has the N(0,1) asymptotic distribution for any ${\alpha\gt2}$. In Figure 7.2(a) we display the finite sample densities of the normalized estimator $\sqrt{n \frac{\alpha-2}{\alpha}}\left(\widehat{\beta} _ {1}-\beta _ {1}\right)$, setting $n=100$ and varying the parameter $\alpha$. For $\alpha=3.0$ the density is very close to the N(0, 1) density. As $\alpha$ diminishes the density changes significantly, concentrating most of the probability mass around zero.

**Note (printed slip).** The text says that for α = 3.0 the density is very close to the N(0,1) density, but Figure 7.2(a) has no curve for α = 3.0. Its legend lists α = 2.05, 2.1, 2.2 and 2.4, together with the N(0,1) density.

**Note (addendum).** Mathematical completion: For $f(e) = \frac{\alpha}{2}\vert e\vert^{-\alpha-1}\mathbb{1}\lbrace\vert e\vert \ge 1\rbrace$ (${\alpha \gt 2}$), symmetry and $\int _ {1}^{\infty} \alpha u^{r-\alpha-1}\thinspace du = \alpha/(\alpha - r)$ ($r \lt \alpha$) confirm $𝔼[e] = 0$ and $\mathop{\mathrm{var}}\nolimits[e] = \alpha/(\alpha - 2)$, while $𝔼[e^{4}] = \infty$ for every ${2 \lt \alpha \le 4}$ (including all curves ${\alpha \in \lbrace2.05, 2.1, 2.2, 2.4\rbrace}$ in Figure 7.2(a) and $\alpha = 3.0$). Thus `Assumption 7.2` actually fails for ${2 \lt \alpha \le 4}$; nevertheless, because $\widetilde{X} = (X, 1)'$ ($X \sim \mathrm{N}(0, 1){}$) is independent of $e$, $𝑸 _ {\widetilde{X}\widetilde{X}} = 𝑰 _ {2} \gt 0$ and $𝔼[\Vert\widetilde{X}\Vert^{2}e^{2}] = 𝔼[X^{2} + 1]𝔼[e^{2}] = 2\alpha/(\alpha - 2) \lt \infty$ hold for all ${\alpha \gt 2}$, so the sharper score-covariance CLT (`Theorem 7.2`, `Theorem 7.3` completion) still yields $\sqrt{n\frac{\alpha-2}{\alpha}}(\widehat{\beta} _ {1} - \beta _ {1}) \xrightarrow{d} \mathrm{N}(0, 1)$. As ${\alpha \downarrow 2}$, the rescaled error $\sqrt{\frac{\alpha-2}{\alpha}}e _ {i}$ shrinks bulk observations $\vert e _ {i}\vert = O(1)$ by $\sqrt{\alpha - 2} \to 0$ while compensating variance through rare Pareto tail spikes, concentrating the $n = 100$ sampling density sharply near ${0}$.

**Note.** Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 247-247; manuscript p. 167.

---

### Example (7.3 powers of normal errors)

**Depends on:** Theorem 7.3

**Statement.**
Another example is shown in Figure 7.2(b). Here the model is $Y=\beta+e$ where

$$
    e=\frac{u^{r}-𝔼\left[u^{r}\right]}{\left(𝔼\left[u^{2 r}\right]-\left(𝔼\left[u^{r}\right]\right)^{2}\right)^{1 / 2}} \qquad (7.12)
$$

and $u \sim \mathrm{\nobreakspace N}(0,1)$. We show the sampling distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ for $n=100$, varying $r=1,4,6$ and 8. As $r$ increases, the sampling distribution becomes highly skewed and non-normal. The lesson from Figure 7.2 is that the N(0,1) asymptotic approximation is never guaranteed to be accurate.

*[Figure 7.2: image not reproduced; see manuscript p. 168.]*
(a) Double Pareto Error     (b) Error Process (7.12)

Figure 7.2: Density of Normalized OLS Estimator

**Note (addendum).** Mathematical completion: For $u \sim \mathrm{N}(0, 1)$ and any integer $r \ge 1$, `Theorem 5.1` gives finite moments $𝔼[u^{2r}] = (2r - 1)!!$, $𝔼[u^{r}] = 0$ for odd $r$, and $𝔼[u^{r}] = (r - 1)!!$ for even $r$; since $u^{r}$ is nonconstant a.s., strict Cauchy–Schwarz gives $\mathop{\mathrm{var}}\nolimits[u^{r}] = 𝔼[u^{2r}] - (𝔼[u^{r}])^{2} \gt 0$, so $e$ in (7.12) is well-defined with $𝔼[e] = 0$, $\mathop{\mathrm{var}}\nolimits[e] = 1$, and finite moments of all orders (`Assumption 7.2` holds with $X \equiv 1$, $\widehat{\beta} = \bar{Y}$, and $\sqrt{n}(\widehat{\beta} - \beta) = n^{-1/2}\sum _ {i=1}^{n} e _ {i} \xrightarrow{d} \mathrm{N}(0, 1){}$). For even powers $r \in \lbrace4, 6, 8\rbrace$, $u^{r} \ge 0$ makes $e$ bounded below at $-𝔼[u^{r}]/\sqrt{\mathop{\mathrm{var}}\nolimits[u^{r}]}$ with rapidly growing third cumulant $\kappa _ {3}(e) = 𝔼[e^{3}] \approx (3r - 1)!!/((2r - 1)!!)^{3/2}$ (e.g., $\kappa _ {3} \approx 4.57$ at $r = 4$ and $\kappa _ {3} \approx 67.0$ at $r = 8$), inflating the leading $-n^{-1/2}(\kappa _ {3}/6)(x^{2} - 1)\phi(x)$ Edgeworth skewness distortion at $n = 100$ (`hansen_2022_probabilitystatistics :: Result (9.8 Edgeworth expansion of the sample mean)`).

**Note.** Figure 7.2 contains both simulation panels. The Double Pareto simulation is described in the preceding passage. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 249-260; manuscript p. 167-168.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (7.4 homoskedastic probability contours)

**Depends on:** Result (7.4 correlation of two slope estimators)

**Statement.**
For illustration, Figure 7.3(a) displays the probability contours of the joint asymptotic distribution of $\widehat{\beta} _ {1}-\beta _ {1}$ and $\widehat{\beta} _ {2}-\beta _ {2}$ when $\beta _ {1}=\beta _ {2}=0$ and $\rho=0.5$. The coefficient estimators are negatively correlated because the regressors are positively correlated. This means that if $\widehat{\beta} _ {1}$ is unusually negative, it is likely that $\widehat{\beta} _ {2}$ is unusually positive, or conversely. It is also unlikely that we will observe both $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ unusually large and of the same sign.

**Note (addendum).** Mathematical completion: Assuming $\sigma^{2} \gt 0$, $\rho = 1/2$ gives $𝑽 _ {\beta}^{0} = \frac{4\sigma^{2}}{3}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr] \gt 0$ with precision matrix $(𝑽 _ {\beta}^{0})^{-1} = \sigma^{-2}𝑸 _ {XX} = \sigma^{-2}\bigl[\substack{1\cr 1/2}\mkern4mu \substack{1/2\cr 1}\bigr]$, so the density contours of the Gaussian approximation to $\widehat{\beta} - \beta$ (`Definition (5.3 multivariate normal distribution)`) are the ellipses $\lbrace b \in ℝ^{2} : b _ {1}^{2} + b _ {1}b _ {2} + b _ {2}^{2} = c\rbrace$ ($c \gt 0$), whose major axis lies along the negatively sloped line $b _ {2} = -b _ {1}$ (eigenvalue $2\sigma^{2}$ of $𝑽 _ {\beta}^{0}$) and minor axis along $b _ {2} = b _ {1}$ (eigenvalue $\frac{2}{3}\sigma^{2}$).

**Note.** Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 275-275; manuscript p. 168.

---

### Example (7.4 heteroskedastic probability contours)

**Depends on:** Definition (7.3 asymptotic covariance matrix and sandwich form), Example (7.4 homoskedastic probability contours)

**Statement.**
This finding that the correlation of the regressors is of opposite sign of the correlation of the coefficient estimates is sensitive to the assumption of homoskedasticity. If the errors are heteroskedastic then this relationship is not guaranteed.

This can be seen through a simple constructed example. Suppose that $X _ {1}$ and $X _ {2}$ only take the values $\lbrace-1, +1\rbrace$, symmetrically, with $ℙ\left[X _ {1}=X _ {2}=1\right]=ℙ\left[X _ {1}=X _ {2}=-1\right]=3 / 8$, and $ℙ\left[X _ {1}=1, X _ {2}=-1\right]=$ $ℙ\left[X _ {1}=-1, X _ {2}=1\right]=1 / 8$. You can check that the regressors are mean zero, unit variance and correlation 0.5, which is identical with the setting displayed in Figure 7.3(a).

Now suppose that the error is heteroskedastic. Specifically, suppose that $𝔼\left[e^{2} \mid X _ {1}=X _ {2}\right]=5 / 4$ and $𝔼\left[e^{2} \mid X _ {1} \neq X _ {2}\right]=1 / 4$. You can check that $𝔼\left[e^{2}\right]=1, 𝔼\left[X _ {1}^{2} e^{2}\right]=𝔼\left[X _ {2}^{2} e^{2}\right]=1$ and $𝔼\left[X _ {1} X _ {2} e _ {i}^{2}\right]=7 / 8$.
Therefore

$$
    \begin{aligned}
    𝑽 _ {\beta} & =𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} \cr
    & =\frac{9}{16}\left[\begin{array}{cc}
    1 & -\frac{1}{2} \cr
    -\frac{1}{2} & 1
    \end{array}\right]\left[\begin{array}{ll}
    1 & \frac{7}{8} \cr
    \frac{7}{8} & 1
    \end{array}\right]\left[\begin{array}{cc}
    1 & -\frac{1}{2} \cr
    -\frac{1}{2} & 1
    \end{array}\right] \cr
    & =\frac{4}{3}\left[\begin{array}{ll}
    1 & \frac{1}{4} \cr
    \frac{1}{4} & 1
    \end{array}\right] .
    \end{aligned}
$$

Thus the coefficient estimators $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are positively correlated (their correlation is 1/4.) The joint probability contours of their asymptotic distribution is displayed in Figure 7.3(b). We can see how the two estimators are positively associated.

What we found through this example is that in the presence of heteroskedasticity there is no simple relationship between the correlation of the regressors and the correlation of the parameter estimators.

*[Figure 7.3: image not reproduced; see manuscript p. 169.]*
(a) Homoskedastic Case     (b) Heteroskedastic Case

Figure 7.3: Contours of Joint Distribution of $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$

**Note (printed slip).** The last moment in the sentence is printed as E[X₁X₂eᵢ²] = 7/8, with a stray observation subscript i on the error. Read E[X₁X₂e²] = 7/8, a population moment like the others in the sentence. Exercise 7.4(f) prints it without the subscript.

**Note (printed slip).** The display prints V_β = (9/16) × (product of three matrices) = (4/3) × [1, 1/4; 1/4, 1]. Both scalars are wrong. Here Q_XX = [1, 1/2; 1/2, 1], so its inverse is (4/3) × [1, −1/2; −1/2, 1], and the factor in front of the three matrices is (4/3)² = 16/9, not 9/16. The product of the three printed matrices is (3/8) × [1, 1/4; 1/4, 1], so V_β = (2/3) × [1, 1/4; 1/4, 1], not (4/3) × [1, 1/4; 1/4, 1]. The correlation 1/4 between the two estimators is unaffected.

**Note (addendum).** Mathematical completion: A concrete probability space realizing all stated conditions under `Assumption 7.2` with valid orthogonality $𝔼[X e] = 0$ sets $(X _ {1}, X _ {2}) \in \lbrace-1, +1\rbrace^{2}$ with the given probabilities, $\beta = 0$, and $Y = e$ where $e \mid (X _ {1}, X _ {2}) \sim \mathrm{N}(0, 5/4)$ on $\lbrace X _ {1} = X _ {2}\rbrace$ (probability ${6}/8 = 3/4$) and $\mathrm{N}(0, 1/4)$ on $\lbrace X _ {1} \ne X _ {2}\rbrace$ (probability ${2}/8 = 1/4$), so bounded $(X _ {1}, X _ {2})$ and conditional normality guarantee finite moments of all orders and $𝔼[e \mid X _ {1}, X _ {2}] = 0$. In general, for unit-variance mean-zero regressors with correlation $\rho \in (-1, 1)$, expanding $𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}$ shows $[𝑽 _ {\beta}] _ {12} = (1 - \rho^{2})^{-2}[(1 + \rho^{2})\Omega _ {12} - \rho(\Omega _ {11} + \Omega _ {22})]$, so positive regressor correlation ${\rho \gt 0}$ coexists with positive estimator correlation $[𝑽 _ {\beta}] _ {12} \gt 0$ if and only if $(1 + \rho^{2})\Omega _ {12} \gt \rho(\Omega _ {11} + \Omega _ {22})$ (here $\frac{5}{4}\cdot\frac{7}{8} = \frac{35}{32} \gt 1 = \frac{1}{2}(1 + 1)$, tilting the major contour axis to $b _ {2} = b _ {1}$).

**Note.** Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 277-311; manuscript p. 168-169.

---

### Example (7.10 ratio of coefficients)

**Depends on:** Theorem 7.9

**Statement.**
To illustrate the case of a nonlinear transformation take the example $\theta=\beta _ {j} / \beta _ {l}$ for $j \neq l$. Then

$$
    𝑹=\frac{\partial}{\partial \beta} r(\beta)=\left(\begin{array}{c}
    \frac{\partial}{\partial \beta _ {1}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {j}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {\ell}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {k}}\left(\beta _ {j} / \beta _ {l}\right)
    \end{array}\right)=\left(\begin{array}{c}
    0 \cr
    \vdots \cr
    1 / \beta _ {l} \cr
    \vdots \cr
    -\beta _ {j} / \beta _ {l}^{2} \cr
    \vdots \cr
    0
    \end{array}\right) \qquad (7.26)
$$

so

$$
    𝑽 _ {\theta}=𝑽 _ {j j} / \beta _ {l}^{2}+𝑽 _ {l l} \beta _ {j}^{2} / \beta _ {l}^{4}-2 𝑽 _ {j l} \beta _ {j} / \beta _ {l}^{3}
$$

where $𝑽 _ {a b}$ denotes the $a b^{t h}$ element of $𝑽 _ {\beta}$.

**Note (addendum).** Mathematical completion: Requires $k \ge 2$ and the omitted identification/regularity condition $\beta _ {l} \ne 0$ (note lines 137 and 689 print $\beta _ {\ell}$ once in the middle of $\beta _ {l}$). On the open domain $U = \lbrace b \in ℝ^{k} : b _ {l} \ne 0\rbrace \ni \beta$, $r(b) = b _ {j}/b _ {l}$ is $C^{\infty}$ with gradient $𝑹 = \beta _ {l}^{-1}e _ {j} - \beta _ {j}\beta _ {l}^{-2}e _ {l}$ satisfying $\Vert 𝑹\Vert^{2} = \beta _ {l}^{-2} + \beta _ {j}^{2}\beta _ {l}^{-4} \ge \beta _ {l}^{-2} \gt 0$ (`Assumption 7.3` holds with $q = 1$), and expanding $𝑹'𝑽 _ {\beta}𝑹$ using symmetry $𝑽 _ {l j} = 𝑽 _ {j l}$ gives the displayed variance. If $\beta _ {l} = 0$ (violating `Assumption 7.3`), $\widehat{\beta} _ {j}/\widehat{\beta} _ {l}$ diverges in probability when $\beta _ {j} \ne 0$ and converges in distribution to a non-Gaussian Cauchy-type ratio of correlated normals $(\sqrt{n}\widehat{\beta} _ {j})/(\sqrt{n}\widehat{\beta} _ {l})$ when $\beta _ {j} = 0$ (Fieller (1954)).

**Note.** Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 681-709; manuscript p. 176.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)

---

### Example (7.11 log wage transformations)

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.10 asymptotic covariance matrix estimator)

**Statement.**
We illustrate using the log wage regression

$$
    \log (\mathit{wage})=\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}^{2} / 100+\beta _ {4}+e .
$$

Consider the following three parameters of interest.

1. Percentage return to education:

$$
    \theta _ {1}=100 \beta _ {1}
$$

(100 times the partial derivative of the conditional expectation of log(wage) with respect to education.)

2. Percentage return to experience for individuals with 10 years of experience:

$$
    \theta _ {2}=100 \beta _ {2}+20 \beta _ {3}
$$

(100 times the partial derivative of the conditional expectation of log wages with respect to experience, evaluated at experience $=10$.)

3. Experience level which maximizes expected log wages:

$$
    \theta _ {3}=-50 \beta _ {2} / \beta _ {3}
$$

(The level of experience at which the partial derivative of the conditional expectation of log(wage) with respect to experience equals 0.)

The ${4 \times 1}$ vector $𝑹$ for these three parameters is

$$
    𝑹=\left(\begin{array}{c}
    100 \cr
    0 \cr
    0 \cr
    0
    \end{array}\right), \quad\left(\begin{array}{c}
    0 \cr
    100 \cr
    20 \cr
    0
    \end{array}\right), \quad\left(\begin{array}{c}
    0 \cr
    -50 / \beta _ {3} \cr
    50 \beta _ {2} / \beta _ {3}^{2} \cr
    0
    \end{array}\right),
$$

respectively.

We use the subsample of married Black women (all experience levels) which has 982 observations. The point estimates and standard errors are

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

The standard errors are the square roots of the HC2 covariance matrix estimate

$$
    \overline{𝑽} _ {\widehat{\beta}}=\left(\begin{array}{cccc}
    0.632 & 0.131 & -0.143 & -11.1 \cr
    0.131 & 0.390 & -0.731 & -6.25 \cr
    -0.143 & -0.731 & 1.48 & 9.43 \cr
    -11.1 & -6.25 & 9.43 & 246
    \end{array}\right) \times 10^{-4} . \qquad (7.32)
$$

We calculate that

$$
    \begin{gathered}
    \widehat{\theta} _ {1}=100 \widehat{\beta} _ {1}=100 \times 0.118=11.8 \cr
    s\left(\widehat{\theta} _ {1}\right)=\sqrt{100^{2} \times 0.632 \times 10^{-4}}=0.8 \cr
    \widehat{\theta} _ {2}=100 \widehat{\beta} _ {2}+20 \widehat{\beta} _ {3}=100 \times 0.016-20 \times 0.022=1.16 \cr
    s\left(\widehat{\theta} _ {2}\right)=\sqrt{\left(\begin{array}{ll}
    100 & 20
    \end{array}\right)\left(\begin{array}{cc}
    0.390 & -0.731 \cr
    -0.731 & 1.48
    \end{array}\right)\binom{100}{20} \times 10^{-4}}=0.55 \cr
    \widehat{\theta} _ {3}=-50 \widehat{\beta} _ {2} / \widehat{\beta} _ {3}=50 \times 0.016 / 0.022=35.2 \cr
    s\left(\widehat{\theta} _ {3}\right)=\sqrt{\left(\begin{array}{lll}
    -50 / \widehat{\beta} _ {3} & 50 \widehat{\beta} _ {2} / \widehat{\beta} _ {3}^{2}
    \end{array}\right)\left(\begin{array}{cc}
    0.390 & -0.731 \cr
    -0.731 & 1.48
    \end{array}\right)\binom{-50 / \widehat{\beta} _ {3}}{50 \widehat{\beta} _ {2} / \widehat{\beta} _ {3}^{2}} \times 10^{-4}}=7.0 .
    \end{gathered}
$$

The calculations show that the estimate of the percentage return to education is $12 {\char"25}$ per year with a standard error of 0.8. The estimate of the percentage return to experience for those with 10 years of experience is 1.2\% per year with a standard error of 0.6. The estimate of the experience level which maximizes expected log wages is 35 years with a standard error of 7 .

In Stata the `nlcom` command can be used after estimation to perform the same calculations. To illustrate, after estimation of (7.31) use the commands given below. In each case, Stata reports the coefficient estimate, asymptotic standard error, and 95\% confidence interval.

**Stata Commands**

```stata
nlcom 100*_b[education]
nlcom 100*_b[experience]+20*_b[exp2]
nlcom -50*_b[experience]/_b[exp2]
```

**Note (printed slip).** The line θ̂₃ = −50 β̂₂/β̂₃ = 50 × 0.016/0.022 = 35.2 does not hold with the rounded coefficients shown: 50 × 0.016/0.022 = 36.4. The value 35.2, quoted in the text as 35 years, presumably comes from the unrounded estimates. The same applies to s(θ̂₃) = 7.0, for which the rounded inputs give about 7.5.

**Note (printed slip).** The standard error of θ̂₂ is printed as s(θ̂₂) = 0.55, and the paragraph below quotes it as 0.6. The quadratic form displayed, (100, 20) × [0.390, −0.731; −0.731, 1.48] × (100, 20)′ × 10⁻⁴ = 0.1568, has square root 0.40. The correct value 0.4 is the one used for this parameter in the confidence interval of Section 7.13, and 0.157 is its variance in the covariance matrix of Section 7.18.

**Note (addendum).** Mathematical completion: Interpreting $\theta _ {1}, \theta _ {2}, \theta _ {3}$ as partial derivatives and argmax of $𝔼[\log(\mathit{wage}) \mid \mathit{education}, \mathit{experience}]$ assumes the quadratic CEF specification $𝔼[e \mid \mathit{education}, \mathit{experience}] = 0$ (otherwise they describe the best quadratic linear projection). Differentiating $x \mapsto \beta _ {2}x + \beta _ {3}x^{2}/100$ gives marginal return $\beta _ {2} + (\beta _ {3}/50)x$ (equal to $0.01\theta _ {2}$ at $x = 10$) and second derivative $\beta _ {3}/50$: thus $\theta _ {3} = -50\beta _ {2}/\beta _ {3}$ is a well-defined unique global *maximizer* satisfying `Assumption 7.3` if and only if $\beta _ {3} \lt 0$ (strict concavity; if $\beta _ {3} = 0$, $\theta _ {3}$ is undefined and `Assumption 7.3` fails, while if $\beta _ {3} \gt 0$, $\theta _ {3}$ is a minimizer). Because $\widehat{\beta} _ {3} = -0.022$ has $\vert T(\beta _ {3} = 0)\vert \approx 1.83$, proximity of $\widehat{\beta} _ {3}$ to ${0}$ inflates $\Vert\widehat{𝑹} _ {3}\Vert$ via $\widehat{\beta} _ {3}^{-2}$ and accounts for the large standard error $s(\widehat{\theta} _ {3}) \approx 7.0$.

**Note.** The shared regression and HC2 matrix are used for three parameters. The Stata command box ends the illustration. Section 7.11 Asymptotic Standard Errors. Source passage: Ch_07/Ch_07.md, lines 778-877; manuscript p. 177-179.

---

### Example (7.13 return to education interval)

**Depends on:** Example (7.11 log wage transformations), Definition (7.13 conventional asymptotic confidence interval)

**Statement.**
For illustration, consider the three examples presented in Section 7.11 based on the log wage regression for married Black women.

Percentage return to education. A 95\% asymptotic confidence interval is $11.8 \pm 1.96 \times 0.8=[10.2, 13.3]$. This is reasonably tight.

**Note (addendum).** Mathematical completion: For $\theta _ {1} = 100\beta _ {1}$, $𝑹 _ {1} = (100, 0, 0, 0)'$ is constant of rank ${1}$ (`Assumption 7.3`), and using the unrounded variance entry $[\overline{𝑽} _ {\widehat{\beta}}] _ {11} = 0.632 \times 10^{-4}$ from (7.32) gives $s(\widehat{\theta} _ {1}) = \sqrt{0.632} \approx 0.7950$ and half-width ${1.96 \times 0.7950 \approx 1.558}$ (so an unrounded estimate $\widehat{\theta} _ {1} \approx 11.78$ yields $[10.22, 13.34]$, rounded to $[10.2, 13.3]$, whereas literally evaluating $11.8 + 1.96 \times 0.8$ gives ${13.368}$).

**Note.** Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 984-986; manuscript p. 181.

---

### Example (7.13 return to experience interval)

**Depends on:** Example (7.11 log wage transformations), Definition (7.13 conventional asymptotic confidence interval)

**Statement.**
Percentage return to experience (per year) for individuals with 10 years experience. A 90\% asymptotic confidence interval is $1.1 \pm 1.645 \times 0.4=[0.5,1.8]$. The interval is positive but broad. This indicates that the return to experience is positive, but of uncertain magnitude.

**Note (printed slip).** The interval is printed as 1.1 ± 1.645 × 0.4 = [0.5, 1.8]. Section 7.11 reports the point estimate as 1.16, and the endpoints [0.5, 1.8] are those of 1.16 ± 1.645 × 0.4; with 1.1 the lower endpoint would be 0.4. The standard error 0.4 used here is the correct one: it is the square root of the quadratic form displayed in Section 7.11, whose result is misprinted there as 0.55 and quoted as 0.6.

**Note (addendum).** Mathematical completion: At nominal level $1 - \alpha = 0.90$ ($\alpha = 0.10$), `Theorem 7.12` uses $c = \Phi^{-1}(0.95) \approx 1.64485$; combining the Section 7.11 point estimate $\widehat{\theta} _ {2} = 1.16$ with the exact HC2 standard error $s(\widehat{\theta} _ {2}) = \sqrt{0.1568} \approx 0.3960$ from (7.32) gives $1.16 \pm 1.64485 \times 0.3960 = [0.509, 1.811]$, matching the reported rounded interval $[0.5, 1.8]$.

**Note.** The interval uses 0.4, consistent with the HC2 quadratic form in Section 7.11, whose displayed result is 0.55. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 988-988; manuscript p. 181.

---

### Example (7.13 experience at peak wages)

**Depends on:** Example (7.11 log wage transformations), Definition (7.13 conventional asymptotic confidence interval)

**Statement.**
Experience level which maximizes expected log wages. An 80\% asymptotic confidence interval is $35 \pm 1.28 \times 7=[26,44]$. This is rather imprecise, indicating that the estimates are not very informative regarding this parameter.

**Note (addendum).** Mathematical completion: At nominal level $1 - \alpha = 0.80$ ($\alpha = 0.20$), $c = \Phi^{-1}(0.90) \approx 1.28155$ gives $35.2 \pm 1.28155 \times 7.0 = [26.2, 44.2]$ (reported as $[26, 44]$ from unrounded inputs). Because $\theta _ {3} = -50\beta _ {2}/\beta _ {3}$ is a nonlinear ratio whose denominator has modest $t$-ratio $\vert\widehat{\beta} _ {3}\vert/s(\widehat{\beta} _ {3}) \approx 0.022/0.012 \approx 1.83$, the symmetric delta-method interval can differ substantially in finite samples from Fieller's exact linear-combination inversion set $\lbrace\theta \in ℝ : \vert50\widehat{\beta} _ {2} + \theta\widehat{\beta} _ {3}\vert \le c\thinspace s(50\widehat{\beta} _ {2} + \theta\widehat{\beta} _ {3})\rbrace$ (Fieller (1954)), which avoids dividing by $\widehat{\beta} _ {3}$ and becomes unbounded whenever $\vert\widehat{\beta} _ {3}\vert/s(\widehat{\beta} _ {3}) \le c$.

**Note.** This is the third interval from the log wage regression for married Black women introduced in Section 7.11. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 990-990; manuscript p. 182.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)

---

### Example (7.14 wage on education)

**Depends on:** Result (7.14 pointwise regression interval)

**Statement.**
To illustrate we return to the log wage regression (3.12) of Section 3.7. The estimated regression equation is

$$
    \widehat{\log (\mathit{wage})}=x^{\prime} \widehat{\beta}=0.155 x+0.698
$$

where $x=\mathit{education}$. The covariance matrix estimate from (4.43) is

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(\begin{array}{cc}
    0.001 & -0.015 \cr
    -0.015 & 0.243
    \end{array}\right) .
$$

Thus the 95\% confidence interval for the regression is

$$
    0.155 x+0.698 \pm 1.96 \sqrt{0.001 x^{2}-0.030 x+0.243} .
$$

The estimated regression and 95\% intervals are shown in Figure 7.4(a). Notice that the confidence bands take a hyperbolic shape. This means that the regression line is less precisely estimated for large and small values of *education*.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.155 \textit{education}+0.698 . \qquad (3.12)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} & =\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1}\left(\begin{array}{ll}
    763.26 & 48.513 \cr
    48.513 & 3.1078
    \end{array}\right)\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1} \cr
    & =\left(\begin{array}{cc}
    0.001 & -0.015 \cr
    -0.015 & 0.243
    \end{array}\right) . \qquad (4.43)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Writing $z(x) = (x, 1)' \in ℝ^{2}$ for scalar $x = \mathit{education}$ (where the display writes $x'\widehat{\beta}$ as shorthand for $z(x)'\widehat{\beta}$), the estimated variance quadratic $z(x)'\widehat{𝑽} _ {\widehat{\beta}}z(x) = 0.001x^{2} - 0.030x + 0.243 = 0.001(x - 15)^{2} + 0.018$ is strictly positive for every $x \in ℝ$ (discriminant $(-0.030)^{2} - 4(0.001)(0.243) = -7.2 \times 10^{-5} \lt 0$), attaining its minimum standard error $\sqrt{0.018} \approx 0.134$ at $x = 15$ years of education and growing asymptotically linearly like $0.001^{1/2}\vert x - 15\vert$ away from ${15}$ (producing the two branches of a hyperbola).

**Note.** Section 7.14 Regression Intervals. Source passage: Ch_07/Ch_07.md, lines 1009-1030; manuscript p. 182.

---

### Example (7.14 wage on experience)

**Depends on:** Result (7.14 pointwise regression interval), Example (7.11 log wage transformations)

**Statement.**
Plots of the estimated regression line and confidence intervals are especially useful when the regression includes nonlinear terms. To illustrate consider the log wage regression (7.31) which includes experience and its square and covariance matrix estimate (7.32). We are interested in plotting the regression estimate and regression intervals as a function of *experience*. Since the regression also includes *education*, to plot the estimates in a simple graph we fix *education* at a specific value. We select *education*=12. This only affects the level of the estimated regression since *education* enters without an interaction. Define the points of evaluation

$$
    z(x)=\left(\begin{array}{c}
    12 \cr
    x \cr
    x^{2} / 100 \cr
    1
    \end{array}\right)
$$

where $x=\mathit{experience}$.

*[Figure 7.4: image not reproduced; see manuscript p. 183.]*
(a) Wage on Education     (b) Wage on Experience

Figure 7.4: Regression Intervals

The 95\% regression interval for $\mathit{education}=12$ as a function of $x=\mathit{experience}$ is

$$
    \begin{aligned}
    & 0.118 \times 12+0.016 x-0.022 x^{2} / 100+0.947 \cr
    & \pm 1.96 \sqrt{z(x)^{\prime}\left(\begin{array}{cccc}
    0.632 & 0.131 & -0.143 & -11.1 \cr
    0.131 & 0.390 & -0.731 & -6.25 \cr
    -0.143 & -0.731 & 1.48 & 9.43 \cr
    -11.1 & -6.25 & 9.43 & 246
    \end{array}\right) z(x) \times 10^{-4}} \cr
    & =0.016 x-.00022 x^{2}+2.36 \cr
    & \pm 0.0196 \sqrt{70.608-9.356 x+0.54428 x^{2}-0.01462 x^{3}+0.000148 x^{4}} .
    \end{aligned}
$$

The estimated regression and $95 {\char"25}$ intervals are shown in Figure 7.4(b). The regression interval widens greatly for small and large values of experience indicating considerable uncertainty about the effect of experience on mean wages for this population. The confidence bands take a more complicated shape than in Figure 7.4(a) due to the nonlinear specification.

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

$$
    \overline{𝑽} _ {\widehat{\beta}}=\left(\begin{array}{cccc}
    0.632 & 0.131 & -0.143 & -11.1 \cr
    0.131 & 0.390 & -0.731 & -6.25 \cr
    -0.143 & -0.731 & 1.48 & 9.43 \cr
    -11.1 & -6.25 & 9.43 & 246
    \end{array}\right) \times 10^{-4} . \qquad (7.32)
$$

**Note (addendum).** Mathematical completion: Expanding $z(x)'𝑴z(x)$ for $z(x) = (12, x, x^{2}/100, 1)'$ and the ${4 \times 4}$ matrix $𝑴 = 10^{4}\overline{𝑽} _ {\widehat{\beta}}$ in (7.32) verifies all five polynomial coefficients exactly: constant term $12^{2}(0.632) + 2(12)(-11.1) + 246 = 70.608$; $x$-coefficient ${2}[12(0.131) - 6.25] = -9.356$; $x^{2}$-coefficient ${0.390} + 0.02[12(-0.143) + 9.43] = 0.54428$; $x^{3}$-coefficient ${0.02}(-0.731) = -0.01462$; and $x^{4}$-coefficient $10^{-4}(1.48) = 0.000148$, with prefactor $1.96 \times 10^{-2} = 0.0196$ and intercept $0.118(12) + 0.947 = 2.363 \approx 2.36$. Because $z(x)$ traces a parabola in $ℝ^{4}$, the half-width grows quadratically like $0.0196\sqrt{0.000148}\thinspace x^{2}$ as $x$ increases.

**Note.** Section 7.14 Regression Intervals. Source passage: Ch_07/Ch_07.md, lines 1032-1066; manuscript p. 182-183.

---

### Example (7.18 joint wage return region)

**Depends on:** Result (7.18 coverage of the Wald confidence region), Example (7.11 log wage transformations)

**Statement.**
To illustrate the construction of a confidence region, consider the estimated regression (7.31) of

$$
    \widehat{\log (\mathit{wage})}=\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}^{2} / 100+\beta _ {4} .
$$

Suppose that the two parameters of interest are the percentage return to education $\theta _ {1}=100 \beta _ {1}$ and the percentage return to experience for individuals with 10 years experience $\theta _ {2}=100 \beta _ {2}+20 \beta _ {3}$. These two parameters are a linear transformation of the regression parameters with point estimates

$$
    \widehat{\theta}=\left(\begin{array}{cccc}
    100 & 0 & 0 & 0 \cr
    0 & 100 & 20 & 0
    \end{array}\right) \widehat{\beta}=\binom{11.8}{1.2},
$$

and have the covariance matrix estimate

$$
    \widehat{𝑽} _ {\widehat{\theta}}=\left(\begin{array}{cccc}
    0 & 100 & 0 & 0 \cr
    0 & 0 & 100 & 20
    \end{array}\right) \widehat{𝑽} _ {\widehat{\beta}}\left(\begin{array}{cc}
    0 & 0 \cr
    100 & 0 \cr
    0 & 100 \cr
    0 & 20
    \end{array}\right)=\left(\begin{array}{cc}
    0.632 & 0.103 \cr
    0.103 & 0.157
    \end{array}\right)
$$

with inverse

$$
    \widehat{𝑽} _ {\widehat{\theta}}^{-1}=\left(\begin{array}{cc}
    1.77 & -1.16 \cr
    -1.16 & 7.13
    \end{array}\right) .
$$

Thus the Wald statistic is

$$
    \begin{aligned}
    W(\theta) & =(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta}-\theta) \cr
    & =\binom{11.8-\theta _ {1}}{1.2-\theta _ {2}}^{\prime}\left(\begin{array}{cc}
    1.77 & -1.16 \cr
    -1.16 & 7.13
    \end{array}\right)\binom{11.8-\theta _ {1}}{1.2-\theta _ {2}} \cr
    & =1.77\left(11.8-\theta _ {1}\right)^{2}-2.32\left(11.8-\theta _ {1}\right)\left(1.2-\theta _ {2}\right)+7.13\left(1.2-\theta _ {2}\right)^{2} .
    \end{aligned}
$$

The 90\% quantile of the $\chi _ {2}^{2}$ distribution is 4.605 (we use the $\chi _ {2}^{2}$ distribution as the dimension of $\theta$ is two) so an asymptotic 90\% confidence region for the two parameters is the interior of the ellipse $W(\theta)=$ 4.605 which is displayed in Figure 7.5. Since the estimated correlation of the two coefficient estimates is modest (about 0.3) the region is modestly elliptical.

*[Figure 7.5: image not reproduced; see manuscript p. 186.]*
Figure 7.5: Confidence Region for Return to Experience and Return to Education

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

**Note (printed slip).** In the display for V̂\_θ̂ the matrix multiplying V̂\_β̂ on the left is printed with rows (0, 100, 0, 0) and (0, 0, 100, 20), and its transpose is printed on the right: every entry is shifted one column to the right. The correct matrix is the one in the preceding display for θ̂, with rows (100, 0, 0, 0) and (0, 100, 20, 0). The printed result, [0.632, 0.103; 0.103, 0.157], agrees up to rounding with the correct matrix.

**Note (addendum).** Mathematical completion: From $\widehat{𝑽} _ {\widehat{\theta}} = \bigl[\substack{0.632\cr 0.103}\mkern4mu \substack{0.103\cr 0.157}\bigr]$ (with determinant $0.632(0.157) - 0.103^{2} = 0.088615 \gt 0$ and correlation $0.103/\sqrt{0.632 \times 0.157} \approx 0.327$), the ${2 \times 2}$ inverse is $0.088615^{-1}\bigl[\substack{0.157\cr -0.103}\mkern4mu \substack{-0.103\cr 0.632}\bigr] \approx \bigl[\substack{1.7717\cr -1.1623}\mkern4mu \substack{-1.1623\cr 7.1320}\bigr]$, confirming the rounded display, and for $q = 2$ the exact $\chi _ {2}^{2}$ CDF $F _ {2}(u) = 1 - e^{-u/2}$ ($u \ge 0$) gives $c _ {0.90} = -2\ln(0.10) = 2\ln(10) \approx 4.60517$. Note that the coordinate projections of the joint $90{\char"25}$ ellipse $W(\theta) \le 4.605$ onto $\theta _ {1}$ and $\theta _ {2}$ equal $\widehat{\theta} _ {j} \pm \sqrt{4.605}\thinspace s(\widehat{\theta} _ {j}) \approx \widehat{\theta} _ {j} \pm 2.146\thinspace s(\widehat{\theta} _ {j})$, strictly wider than the individual $90{\char"25}$ marginal intervals $\widehat{\theta} _ {j} \pm 1.645\thinspace s(\widehat{\theta} _ {j})$ of Section 7.13.

**Note.** Section 7.18 Confidence Regions. Source passage: Ch_07/Ch_07.md, lines 1152-1209; manuscript p. 185-186.
