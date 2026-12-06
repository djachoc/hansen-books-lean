<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch12.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 17 entries (17 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (12.2 normal likelihood derivatives)

**Depends on:** Definition (12.2 gradient), Definition (12.2 Hessian)

**Statement.**
Take, for example, the normal negative log-likelihood

$$
f\left(\mu, \sigma^{2}\right)=\frac{n}{2} \log (2 \pi)+\frac{n}{2} \log \sigma^{2}+\frac{\sum_{i=1}^{n}\left(X_{i}-\mu\right)^{2}}{2 \sigma^{2}} .
$$

We can calculate that the gradient is

$$
g\left(\mu, \sigma^{2}\right)=\binom{\frac{\partial}{\partial \mu} f\left(\mu, \sigma^{2}\right)}{\frac{\partial}{\partial \sigma^{2}} f\left(\mu, \sigma^{2}\right)}=\binom{-\frac{1}{\sigma^{2}} \sum_{i=1}^{n}\left(X_{i}-\mu\right)}{\frac{n}{2 \sigma^{2}}-\frac{1}{2 \sigma^{4}} \sum_{i=1}^{n}\left(X_{i}-\mu\right)^{2}}
$$

and the Hessian is

$$
\begin{aligned}
\boldsymbol{H}\left(\mu, \sigma^{2}\right) & =\left(\begin{array}{cc}
\frac{\partial^{2}}{\partial \mu^{2}} f\left(\mu, \sigma^{2}\right) & \frac{\partial^{2}}{\partial \mu \partial \sigma^{2}} f\left(\mu, \sigma^{2}\right) \\
\frac{\partial^{2}}{\partial \sigma^{2} \partial \mu} f\left(\mu, \sigma^{2}\right) & \frac{\partial}{\partial\left(\sigma^{2}\right)^{2}} f\left(\mu, \sigma^{2}\right)
\end{array}\right) \\
& =\left(\begin{array}{cc}
{\frac{n}{\sigma^{2}}}^{2} & \frac{1}{\sigma 4} \sum_{i=1}^{n}\left(X_{i}-\mu\right) \\
\frac{1}{\sigma^{4}} \sum_{i=1}^{n}\left(X_{i}-\mu\right) & -\frac{n}{2 \sigma^{4}}+\frac{1}{\sigma^{6}} \sum_{i=1}^{n}\left(X_{i}-\mu\right)^{2}
\end{array}\right) .
\end{aligned}
$$

These can be directly calculated.

**Note (printed slip).** The lower-right operator prints a single ∂ in the numerator where the Hessian requires ∂².

**Note (printed slip).** The upper-left entry squares the entire fraction n/σ², although differentiating the printed gradient gives n/σ².

**Note (printed slip).** The upper-right denominator prints σ followed by a baseline 4 where the symmetric entry uses σ to the fourth power.

**Note (addendum).** Mathematical completion: The normal negative log-likelihood $f(\mu, \sigma^{2})$ (cf. `Definition (3.12 normal distribution)` and `Procedure (10.6 maximum likelihood estimation)`) is defined and $C^{\infty}$ on the open half-plane $\Theta = \mathbb{R} \times (0, \infty)$ ($\sigma^{2} > 0$). Even after correcting the three printed slips in $\boldsymbol{H}(\mu, \sigma^{2})$, $f(\mu, \sigma^{2})$ is not globally convex on $\Theta$: whenever $\sigma^{2} > \frac{2}{n}\sum_{i=1}^{n}(X_{i} - \mu)^{2}$, the $(2, 2)$ entry $H_{22}(\mu, \sigma^{2}) = -\frac{n}{2\sigma^{4}} + \frac{1}{\sigma^{6}}\sum_{i=1}^{n}(X_{i} - \mu)^{2}$ is strictly negative, so $\boldsymbol{H}(\mu, \sigma^{2})$ is indefinite. However, provided the sample is not constant ($\widehat{\sigma}^{2} := \frac{1}{n}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2} > 0$), $g(\mu, \sigma^{2}) = 0$ has the unique stationary point $(\widehat{\mu}, \widehat{\sigma}^{2}) = (\bar{X}_{n}, \widehat{\sigma}^{2}) \in \Theta$, at which the corrected Hessian $\boldsymbol{H}(\widehat{\mu}, \widehat{\sigma}^{2}) = \operatorname{diag}(n/\widehat{\sigma}^{2},\, n/(2\widehat{\sigma}^{4})) > 0$ is symmetric positive definite (Magnus and Neudecker (2019, Theorem 7.4)), and profiling over $\mu$ and $\sigma^{2}$ (`Result (12.8 principle of nested minimization)`) — or reparameterizing into natural exponential-family parameters $(\eta_{1}, \eta_{2}) = (\mu/\sigma^{2}, -1/(2\sigma^{2})) \in \mathbb{R} \times (-\infty, 0)$, under which the negative log-likelihood is globally strictly convex — confirms that $(\widehat{\mu}, \widehat{\sigma}^{2})$ is the unique global minimizer on $\Theta$.

**Note.** The observations are X₁ through Xₙ. Section 3.12 introduces the normal model with mean μ and variance σ². Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 42-69; manuscript p. 250.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Example (12.2 gamma likelihood derivatives)

**Depends on:** Definition (12.2 gradient), Definition (12.2 Hessian)

**Statement.**
As another example, take the gamma distribution. It has negative log-likelihood

$$
f(\alpha, \beta)=n \log \Gamma(\alpha)+n \alpha \log (\beta)+(1-\alpha) \sum_{i=1}^{n} \log \left(X_{i}\right)+\sum_{i=1}^{n} \frac{X_{i}}{\beta} .
$$

The gradient is

$$
g(\alpha, \beta)=\binom{\frac{\partial}{\partial \alpha} f(\alpha, \beta)}{\frac{\partial}{\partial \beta} f(\alpha, \beta)}=\binom{n \frac{d}{d \alpha} \log \Gamma(\alpha)+n \log (\beta)-\sum_{i=1}^{n} \log \left(X_{i}\right)}{\frac{n \alpha}{\beta}-\frac{1}{\beta^{2}} \sum_{i=1}^{n} X_{i}} .
$$

The Hessian is

$$
\boldsymbol{H}(\alpha, \beta)=\left(\begin{array}{cc}
\frac{\partial^{2}}{\partial \alpha^{2}} f(\alpha, \beta) & \frac{\partial^{2}}{\partial \alpha \partial \beta} f(\alpha, \beta) \\
\frac{\partial^{2}}{\partial \beta \partial \alpha} f(\alpha, \beta) & \frac{\partial}{\partial \beta^{2}} f(\alpha, \beta)
\end{array}\right)=\left(\begin{array}{cc}
n \frac{d^{2}}{d \alpha^{2}} \log \Gamma(\alpha) & \frac{n}{\beta} \\
\frac{n}{\beta} & -\frac{n \alpha}{\beta^{2}}+\frac{2}{\beta^{3}} \sum_{i=1}^{n} X_{i}
\end{array}\right) .
$$

Notice that these expressions depend on $\log \Gamma(\alpha)$, its derivative, and second derivative. (The first and second derivatives of $\log \Gamma(\alpha)$ are known as the **digamma** and **trigamma** functions). None are available in closed form. However, all have been studied in numerical analysis so algorithms are coded for numerical computation. This means that the above gradient and Hessian formulas are straightforward to code. The reason this is worth mentioning at this point is that just because a symbol can be written does not mean that it is numerically convenient for computation. It may be, or may not be.

**Note (printed slip).** The lower-right operator prints ∂ over ∂β² where the second derivative on the right calls for ∂² in the numerator.

**Note (addendum).** Mathematical completion: Note first a parameterization change relative to `Definition (3.17 gamma distribution)`: here $\beta > 0$ denotes the *scale* parameter (density $\frac{1}{\Gamma(\alpha)\beta^{\alpha}}x^{\alpha-1}e^{-x/\beta}$, replacing the rate parameter $\beta$ of Section 3.17 by $1/\beta$), and well-posedness and $C^{\infty}$ smoothness of $f(\alpha, \beta)$ require $(\alpha, \beta) \in (0, \infty)^{2}$ and $X_{i} > 0$ for all $i = 1, \dots, n$. Differentiating Weierstrass's series for the digamma function $\psi(\alpha) := \frac{d}{d\alpha}\log\Gamma(\alpha)$ term-by-term shows that the trigamma function $\psi_{1}(\alpha) := \frac{d^{2}}{d\alpha^{2}}\log\Gamma(\alpha) = \sum_{k=0}^{\infty}(\alpha + k)^{-2}$ satisfies the strict telescoping lower bound $\psi_{1}(\alpha) > \sum_{k=0}^{\infty}\frac{1}{(\alpha + k)(\alpha + k + 1)} = \frac{1}{\alpha} > 0$ for all $\alpha > 0$. Nevertheless, $f(\alpha, \beta)$ is not globally convex on $(0, \infty)^{2}$ because $H_{22}(\alpha, \beta) = -\frac{n\alpha}{\beta^{2}} + \frac{2}{\beta^{3}}\sum_{i=1}^{n}X_{i} < 0$ whenever $\beta > 2\bar{X}_{n}/\alpha$. Along the profile curve $\widehat{\beta}(\alpha) = \bar{X}_{n}/\alpha$, however, $H_{11}(\alpha, \widehat{\beta}(\alpha)) = n\psi_{1}(\alpha) > 0$, $H_{22}(\alpha, \widehat{\beta}(\alpha)) = n\alpha^{3}/\bar{X}_{n}^{2} > 0$, and $\det \boldsymbol{H}(\alpha, \widehat{\beta}(\alpha)) = \frac{n^{2}\alpha^{2}}{\bar{X}_{n}^{2}}(\alpha\psi_{1}(\alpha) - 1) > 0$, so $\boldsymbol{H}$ is strictly positive definite at every point satisfying the $\beta$ first-order condition.

**Note.** Section 3.17 introduces the gamma model. Here α and β are its shape and scale, and the sample consists of the Xᵢ in the likelihood. Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 71-95; manuscript p. 250-251.

---

### Example (12.3 Newton root iterations)

**Depends on:** Procedure (12.3 Newton root finding)

**Statement.**
To illustrate consider the function $f(x)=x^{-1 / 2} \exp (x)-2^{-1 / 2} \exp (2)$ which has root $x_{0}=2$. Figure 12.1(a) displays the function on the interval [1, 4] with the solid line. A Newton sequence is displayed by the marked points and arrows. The starting point is $x_{1}=4$ and is marked as "1". The arrow from 1 shows the calculated derivative vector. The projected root is $x_{2}=3.1$ and is marked as "2". The arrow from 2 shows the derivative vector. The projected root is $x_{3}=2.4$ and is marked as "3". This continues to $x_{4}=2.06$ and $x_{5}=2.00$. The root is marked with the open circle In this example the algorithm converges in 5 iterations, which requires 10 function evaluations (5 function and 5 derivative calls).

**Note (addendum).** Mathematical completion: On its natural domain $(0, \infty)$, $f(x) = x^{-1/2}e^{x} - 2^{-1/2}e^{2}$ has $f^{\prime}(x) = x^{-1/2}e^{x}(1 - \frac{1}{2x})$ and $f^{\prime\prime}(x) = x^{-1/2}e^{x}((1 - \frac{1}{2x})^{2} + \frac{1}{2x^{2}}) > 0$, so $f$ is strictly convex on $(0, \infty)$ rather than globally monotonic (it decreases strictly on $(0, 1/2]$ and has a second root at $x \approx 0.03965$). Restricted to $[1, 4]$, however, $f^{\prime}(x) > 0$, $f^{\prime\prime}(x) > 0$, and $f(4)f^{\prime\prime}(4) > 0$, so the Fourier–Darboux condition (`Procedure (12.3 Newton root finding)`) guarantees strictly decreasing quadratic convergence $x_{1} = 4 > x_{2} \approx 3.0759 > x_{3} \approx 2.3867 > x_{4} \approx 2.0604 > x_{5} \approx 2.0016 > x_{6} \approx 2.000001 \downarrow 2$ (note that reaching $x_{5}$ from $x_{1}$ is $4$ Newton update steps using $4$ derivative calls and $5$ function calls if $f(x_{5})$ is checked, whereas $5$ update steps reach $x_{6}$).

**Note.** Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 210-210; manuscript p. 254.

---

### Example (12.3 bisection brackets)

**Depends on:** Procedure (12.3 bisection), Example (12.3 Newton root iterations)

**Statement.**
Figure 12.1(b) illustrates the bisection method. The initial bracket is [1,4]. The line segment joining these points is drawn in with midpoint $c=2.5$ marked. The arrow marks $f(c)$. Since $f(c)>0$ the bracket is reset as [1,2.5]. The line segment joining this points is drawn with midpoint 1.75 marked as " $d$ ". We find $f(d)<0$ so the bracket is reset as [1.75, 2.5]. The following line segment is drawn with midpoint 2.12 marked as " $e$ ". We find $f(e)>0$ so the bracket is reset as [1.75,2.12]. The subsequent brackets are [1.94,2.12], [1.94,2.03], [1.98,2.03], [1.98,2.01], and [2.00,2.01]. (These brackets are not marked on the graph as it becomes too cluttered.) Convergence within 0.01 accuracy occurs at the ninth function evaluation. Each iteration reduces the bracket by exactly one-half.

**Note (addendum).** Mathematical completion: On $[1, 4]$, $f(x) = x^{-1/2}e^{x} - 2^{-1/2}e^{2}$ is continuous with $f(1) = e - 2^{-1/2}e^{2} \approx -2.5066 < 0 < 22.0742 \approx f(4)$. Starting from length $b - a = 3$, the eight listed bracket updates correspond to $N = 1, \dots, 8$ midpoint evaluations, ending at the exact dyadic interval $[511/256, 514/256] = [1.99609375, 2.0078125]$ (which rounds to $[2.00, 2.01]$; its exact bracket width is $3/2^{8} \approx 0.01172 > 0.01$, though its midpoint $1025/512 \approx 2.00195$ already has worst-case root error $3/2^{9} \approx 0.00586 < 0.01$). A ninth midpoint evaluation ($N = 9$, which is the $11$&#8288;th function call if $f(1)$ and $f(4)$ are also counted) gives $[511/256, 1025/512]$ with exact bracket width $3/512 \approx 0.00586 < 0.01$.

**Note.** The function being bisected is specified in the Newton example for Figure 12.1(a). Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 218-218; manuscript p. 254.

---

### Example (12.4 Newton minimization iterations)

**Depends on:** Procedure (12.4 scalar Newton minimization)

**Statement.**
To illustrate, consider the function $f(x)=-\log (x)+x / 2$ which has the minimizer $x_{0}=2$. The function was evaluated on the interval [0.1, 4] and is displayed in Figure 12.2(a) with the solid line. The Newton iteration sequence is displayed by the marked points and arrows, using the starting value $x_{1}=0.1$. The derivatives are $f^{\prime}(x)=-x^{-1}+1 / 2$ and $f^{\prime \prime}(x)=x^{-2}$. Thus the updating rule is

$$
x_{i+1}=2 x_{i}-\frac{x_{i}^{2}}{2} .
$$

This produces the iteration sequence $x_{2}=0.195, x_{3}=0.37, x_{4}=0.67, x_{5}=1.12, x_{6}=1.61, x_{7}=1.92$, and $x_{8}=2.00$, which is the minimum, marked with the open circle. Since each iteration requires 3 function calls this requires $N=24$ function evaluations.

**Note (addendum).** Mathematical completion: On $(0, \infty)$, $f(x) = -\log(x) + x/2$ is globally strictly convex ($f^{\prime\prime}(x) = x^{-2} > 0$) with unique minimizer $x_{0} = 2$, and the Newton update $x_{i+1} = 2x_{i} - x_{i}^{2}/2$ obeys the exact quadratic error recursion $2 - x_{i+1} = \frac{1}{2}(2 - x_{i})^{2}$, equivalently $x_{i} = 2(1 - (1 - x_{1}/2)^{2^{i-1}})$ so long as $x_{i} > 0$. This identity shows that undamped Newton converges to $2$ if and only if $x_{1} \in (0, 4)$: even on the plotted interval $[0.1, 4]$, starting at the right endpoint $x_{1} = 4$ gives $x_{2} = 0 \notin (0, \infty)$ (where $\log x$ is undefined), and any $x_{1} > 4$ jumps to $x_{2} < 0$ outside the domain in one step. From $x_{1} = 0.1$, $7$ update steps reach $x_{8} = 2(1 - 0.95^{128}) \approx 1.9972$ (the stated $24$ calls count evaluating all three of $(f, f^{\prime}, f^{\prime\prime})$ at $x_{1}, \dots, x_{8}$, though the pure update formula itself uses only $f^{\prime}$ and $f^{\prime\prime}$).

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 281-287; manuscript p. 256.

---

### Example (12.4 golden-section brackets)

**Depends on:** Procedure (12.4 golden-section search), Example (12.4 Newton minimization iterations), Result (12.4 golden-section bracket length)

**Statement.**
To illustrate, Figure 12.2(b) shows the golden section iteration sequence starting with the bracket [0.1,4] marked with " $a$ " and " $b$ ". We sketched a dotted line between $f(a)$ and $f(b)$, calculated the intermediate points $c=1.6$ and $d=2.5$, marked on the line, and computed $f(c)$ and $f(d)$, marked with the arrows. Since $f(c)<f(d)$ (slightly) we move the right endpoint to $d$, obtaining the bracket $[a, d]=[0.1,2.5]$. We sketched a dotted line between $f(a)$ and $f(d)$ and calculated the new intermediate point $e=1.0$, labeled " $e$ ", with an arrow to $f(e)$. Since $f(e)>f(c)$ we move the left endpoint to $e$, obtaining the bracket $[e, d]=[1.0,2.5]$. We sketched a dotted line between $f(e)$ and $f(d)$, calculated the intermediate point $f=1.9$. Since $f(c)>f(f)$ we move the left endpoint to $c$, obtaining the bracket $[c, d]=[1.6,2.5]$. Each iteration reduces the bracket length by 38\%. By 16 iterations the bracket is [1.99,2.00] with length less than 0.01 . This search required $N=16$ function evaluations.

**Note (addendum).** Mathematical completion: On $[0.1, 4]$, $f(x) = -\log(x) + x/2$ is strictly unimodal since $f^{\prime}(x) = -x^{-1} + 1/2 < 0$ on $[0.1, 2)$ and $f^{\prime}(x) > 0$ on $(2, 4]$, with $f(0.1) \approx 2.3526 > f(c_{0}) \approx 0.3313$ and $f(d_{0}) \approx 0.3348 < f(4) \approx 0.6137$ at $c_{0} \approx 1.5897, d_{0} \approx 2.5103$. Distinguishing bracket-reduction iterations $N$ from function calls ($N + 2$ interior calls, or $N + 4$ if $f(0.1)$ and $f(4)$ are evaluated in step 2): starting from width $3.9$, width first falls below $0.01$ at $N = 13$ reductions ($3.9\varphi^{-13} \approx 0.00749$, bracket $[1.9973, 2.0047]$, $15$ interior calls); $16$ interior calls ($N = 14$ reductions) yield $[1.9973, 2.0019]$ of width $0.00463$; and $N = 16$ reductions ($18$ interior calls) yield $[1.9990, 2.0008]$ of width $3.9\varphi^{-16} \approx 0.00177$.

**Note.** The criterion and interval for Figure 12.2 are specified in the Newton example in this section. Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 352-352; manuscript p. 257.

---

### Example (12.5 multiple local minima)

**Depends on:** Procedure (12.4 scalar Newton minimization), Procedure (12.4 golden-section search)

**Statement.**
*[Figure 12.3: image not reproduced; see manuscript p. 258.]*

Figure 12.3: Multiple Local Minima

The problem of multiple local minima is illustrated by Figure 12.3. Displayed is a function&#8288;${ }^{2}$ $f(x)$ with a local minimum at $x_{1}=-0.5$ and a global minimum at $x_{0} \simeq 1$. The Newton and golden section methods can converge to either $x_{1}$ or $x_{0}$ depending on the starting value and other idiosyncratic choices. If the iteration sequence converges to $x_{1}$ a user can mistakenly believe that the function has been minimized.

${ }^{2}$ The function is $f(x)=-\phi(x+1 / 2)-\phi(6 x-6)$.

**Note (addendum).** Mathematical completion: Using $\phi^{\prime}(z) = -z\phi(z)$ for the standard normal density $\phi(z) = (2\pi)^{-1/2}e^{-z^{2}/2}$ (`Definition (3.12 normal distribution)`), the derivative $f^{\prime}(x) = (x + 1/2)\phi(x + 1/2) + 36(x - 1)\phi(6x - 6)$ vanishes at exactly three points on $\mathbb{R}$: a strict local minimizer near $-0.5$ (analytically $x_{1} \approx -0.5 + 1.39 \times 10^{-16}$, since $f^{\prime}(-0.5) = -54\phi(9) \approx -5.55 \times 10^{-17} \ne 0$, with $f(x_{1}) \approx -0.39894$ and $f^{\prime\prime}(x_{1}) \approx 0.39894 > 0$), an intervening strict local maximizer at $x_{\max} \approx 0.57637$ ($f(x_{\max}) \approx -0.23930$, $f^{\prime\prime}(x_{\max}) \approx -3.1368 < 0$) that separates the basins of attraction, and the unique strict global minimizer at $x_{0} \approx 0.98627$ ($f(x_{0}) \approx -0.52979 < f(x_{1})$, $f^{\prime\prime}(x_{0}) \approx 14.0564 > 0$, with $\lim_{|x| \to \infty}f(x) = 0$ confirming global optimality).

**Note.** The source gives the function in footnote 2. Section 3.12 uses φ for the standard normal density. Section 12.5 Failures of Minimization. Source passage: Ch_12/Ch_12.md, lines 360-362, 368-368, 823-823; manuscript p. 258.

---

### Example (12.6 scaled t likelihood grid)

**Depends on:** Procedure (12.6 multidimensional grid search)

**Statement.**
To illustrate, Figure 12.4(a) displays a scaled student t negative log-likelihood function as a function of the degrees of freedom parameter $r$ and scale parameter $v$. The data are demeaned log wages for Hispanic women with 10 to 15 years of work experience $(n=511)$. This model nests the log normal distribution. By demeaning the series we eliminate the location parameter so we focus on an easy-to-display two-dimensional problem. Figure 12.4(a) displays a contour plot of the negative log-likelihood function for $r \in[2.1,20]$ and $v \in[.1, .7]$, with steps of 0.2 for $r$ and 0.001 for $v$. The number of gridpoints in the two dimensions are 90 and 401 respectively, with a total of 36,090 gridpoints calculated. (A simpler array of 1800 gridpoints are displayed in the figure by the dots.) The global minimum found by grid search is $\widehat{r}=5.4$ and $\widehat{v}=.211$, and is shown at the center of the contour sets.

**Note (addendum).** The text states the scale range [.1, .7] with step 0.001 and 401 scale gridpoints (36,090 total); [.1, .7] at step 0.001 has 601 points, whereas Figure 12.4(a) plots v over [0.1, 0.5], which gives 401 points.

**Note (addendum).** Mathematical completion: Modeling the demeaned log-wage observations $X_{1}, \dots, X_{n}$ as $X_{i} = v T_{i}$ with $T_{i} \sim t_{r}$ (`Definition (3.14 scaled Student t distribution)`) yields the negative log-likelihood $f(r, v) = -n\log\Gamma(\frac{r+1}{2}) + n\log\Gamma(\frac{r}{2}) + \frac{n}{2}\log(\pi r) + n\log v + \frac{r+1}{2}\sum_{i=1}^{n}\log(1 + \frac{X_{i}^{2}}{rv^{2}})$, which is $C^{\infty}$ and finite on all of $(r, v) \in (0, \infty)^{2}$ (restricting the grid to $r \ge 2.1 > 2$ imposes finite variance $\operatorname{var}[X_{i}] = \frac{r}{r - 2}v^{2}$ from `Result (3.14 scaled Student t variance)`, not domain existence of the likelihood). Also, the normal distribution $\mathrm{N}(0, v^{2})$ for log wages (log-normal raw wages) is nested on the boundary as $r \to \infty$ rather than at a finite $r \in (0, \infty)$, since Stirling's formula and $(1 + \frac{x^{2}}{rv^{2}})^{-(r+1)/2} \to e^{-x^{2}/(2v^{2})}$ give $\lim_{r \to \infty}f(r, v) = \frac{n}{2}\log(2\pi) + n\log v + \frac{1}{2v^{2}}\sum_{i=1}^{n}X_{i}^{2}$.

**Note.** Section 3.14 introduces the Student t distribution. The grid in this passage varies degrees of freedom r and scale v. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 384-384; manuscript p. 259.

---

### Example (12.6 steepest descent directions)

**Depends on:** Procedure (12.6 steepest descent), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.4(b) displays the gradients $g_{i}$ of the scaled student t negative log likelihood from nine starting values, with each gradient normalized to have the same length, and each is displayed by an arrow. In this example the gradients have the unusual property that they are nearly vertical, implying that a steepest descent iteration will tend to move mostly the scale parameter $v$ and only minimally $r$. Consequently (in this example) steepest descent will have difficulty finding the minimum.

**Note (addendum).** Mathematical completion: Steepest descent steps in the negative gradient direction $-g_{i}/\|g_{i}\|_{2}$ (orthogonal to the contour lines of $f(r, v)$). Here $|\frac{\partial f}{\partial v}| \gg |\frac{\partial f}{\partial r}|$ because $v \in [0.1, 0.5]$ has a much smaller numerical scale than $r \in [2.1, 20]$ and, for moderate-to-large $r$, the $t_{r}$ log-likelihood varies like $O(r^{-1})$ so $\frac{\partial f}{\partial r} = O(r^{-2})$ while $\frac{\partial f}{\partial v} = O(n/v)$. Because Euclidean steepest descent is not invariant under affine coordinate rescaling, the resulting large spectral condition number $\kappa_{2}(\boldsymbol{H}) = \lambda_{\max}(\boldsymbol{H})/\lambda_{\min}(\boldsymbol{H}) \gg 1$ (Horn and Johnson (2012, Section 5.8)) produces a Kantorovich contraction factor $(\frac{\kappa_{2} - 1}{\kappa_{2} + 1})^{2}$ close to $1$ and severe orthogonal zigzagging across the narrow $v$-valley.

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 414-414; manuscript p. 260.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (12.6 modified Newton directions)

**Depends on:** Procedure (12.6 Newton eigenvalue modification), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.5(a) displays the Newton direction vectors $d_{i}$ for the negative scaled student t log likelihood from the same nine starting values as in Figure 12.4(b), with each gradient normalized to have the same length and displayed as an arrow. For four of the nine points the Hessian is not positive definite so the arrows (the light ones) point away from the global minimum. Making the eigenvalue correction described above the modified Newton directions for these four starting values are displayed using the heavy arrow. All four point towards the global maximum. What happens is that if the unmodified Hessian is used Newton iteration will not converge for many starting values (in this example) but modified Newton iteration converges for the starting values shown.

**Note (printed slip).** The text says “global maximum” for the corrected arrows pointing toward the minimum of the negative log likelihood in panel (a).

**Note (addendum).** Mathematical completion: In Figure 12.5(a) the plotted arrows normalize the Newton step vectors $-d_{i}/\|d_{i}\|_{2}$ (rather than the raw gradients $g_{i}$). Writing $\boldsymbol{H}_{i} = \sum_{k=1}^{m}\lambda_{k}q_{k}q_{k}^{\prime}$ in an orthonormal eigenbasis (Horn and Johnson (2012, Theorem 4.1.5)), the unmodified step $-d_{i} = -\sum_{k=1}^{m}\lambda_{k}^{-1}(q_{k}^{\prime}g_{i})q_{k}$ reverses sign along every eigendirection with $\lambda_{k} < 0$ (pointing uphill toward saddle points or local maxima so $g_{i}^{\prime}(-d_{i})$ can be positive), whereas whenever $\lambda_{k} \ne 0$ and $g_{i} \ne 0$, the modified step $-\boldsymbol{H}_{i}^{*-1}g_{i} = -\sum_{k=1}^{m}|\lambda_{k}|^{-1}(q_{k}^{\prime}g_{i})q_{k}$ satisfies $g_{i}^{\prime}(-\boldsymbol{H}_{i}^{*-1}g_{i}) = -\sum_{k=1}^{m}|\lambda_{k}|^{-1}(q_{k}^{\prime}g_{i})^{2} < 0$, guaranteeing a local descent direction at every non-stationary point.

**Note.** The example uses the wage sample and the starting points of Figure 12.4(b). Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 496-496; manuscript p. 262.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (12.6 trust-region iterations)

**Depends on:** Procedure (12.6 trust-region size update), Example (12.6 scaled t likelihood grid), Procedure (12.4 backtracking)

**Statement.**
To illustrate, Figure 12.5(b) displays a trust region convergence sequence using the negative scaled student t log likelihood from a difficult starting value ( $r=18, v=0.15$ ) where the log-likelihood is highly non-convex. We set the scaling matrix $\boldsymbol{D}$ so that the trust regions have similar scales with respect to the displayed graph, and set the initial trust region constant so that the radius corresponds to one unit in $r$. The trust regions are shown by the circles, with arrows indicating the iteration steps. The iteration sequence moves in the direction of steepest descent, and the trust region constant doubles with each iteration for five iterations until the iteration is close to the global optimum. The first five iterations are constrained with the minimum obtained on the boundary of the trust region. The sixth iteration is an interior solution, with the step selected by backtracking with $\alpha=1 / 8$. The final two iterations are regular Newton steps. The global minimum is found at the eighth iteration.

**Note (addendum).** Mathematical completion: On the initial strongly constrained steps where $\alpha_{i} \gg \|\boldsymbol{D}^{-1/2}\boldsymbol{H}_{i}\boldsymbol{D}^{-1/2}\|_{\mathrm{op}}$, expanding $(\boldsymbol{I}_{m} + \alpha_{i}^{-1}\boldsymbol{D}^{-1}\boldsymbol{H}_{i})^{-1}$ shows that the trust-region step $p_{i} = -(\boldsymbol{H}_{i} + \alpha_{i}\boldsymbol{D})^{-1}g_{i} = -\alpha_{i}^{-1}\boldsymbol{D}^{-1}g_{i} + O(\alpha_{i}^{-2})$ aligns closely with the $\boldsymbol{D}$-scaled steepest-descent direction $-\boldsymbol{D}^{-1}g_{i}$ (which appears as Euclidean steepest descent in the rescaled plot coordinates where the $\boldsymbol{D}$-ellipses (12.5) are circles). Note also that selecting step 6 via backtracking ($\alpha = 1/8$) reflects a hybrid trust-region/line-search implementation, since a pure trust-region algorithm (`Procedure (12.6 trust-region size update)`) handles an over-stepping interior Newton candidate by rejecting the candidate and shrinking $\Delta_{i}$.

**Note.** The criterion is the scaled t negative log likelihood in the wage-grid example. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 591-591; manuscript p. 264.

---

### Example (12.6 Sisyphus and the triangle)

**Depends on:** Procedure (12.6 Nelder-Mead)

**Statement.**
To visualize the method imagine placing a triangle on the side of a hill. You ask your student Sisyphus to move the triangle to the lowest point in the valley, but you cover his eyes so he cannot see where the valley is. He can only feel the slope of the triangle. Sisyphus sequentially moves the triangle downhill by lifting the highest vertex and flipping the triangle over. If this results in a lower value than the other two vertices, he stretches the triangle so that it has double the length pointing downhill. If his flip results in an uphill move (whoops!), then he flips the triangle back and tries contracting the triangle by pushing the vertex towards the middle. If that also does not result in an improvement then Sisyphus returns the triangle to its original position and then shrinks the higher two vertices towards the best vertex so that the triangle is reduced. Sisyphus repeats this until the triangle is resting at the bottom and has been reduced to a small size so that the lowest point can be determined.

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 618-618; manuscript p. 265-266.

---

### Example (12.6 two starting simplexes)

**Depends on:** Procedure (12.6 Nelder-Mead), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.6(a) \& (b) display Nelder-Mead searches starting with two different initial simplex sets. Panel (a) shows a search starting with a simplex in the lower right corner marked as "1". The first two iterations are expansion steps followed by a reflection step which yields the set "4". At that point the algorithm makes a left turn, which requires two contraction steps (to "6"). This is followed by reflection and contraction steps (to "8"), and four reflection steps (to "12"). This is followed by a contraction and reflection step, leading to "14" which is a small set containing the global minimum. The simplex set is still quite wide and has not yet terminated but it is difficult to display further iterations on the figure.

Figure 12.6(b) displays the Nelder-Mead search starting with a large simplex covering most of the relevant parameter space. The first eight iterations are all contraction steps (to "9"), followed by three reflection steps (to "12"). At this point the simplex is a small set containing the global minimum.

**Note.** Both runs use the same scaled t likelihood surface as the wage-grid example. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 620-622; manuscript p. 266.

---

### Example (12.7 scaled t constraints)

**Depends on:** none

**Statement.**
In many cases the function cannot literally be calculated for all values of $\theta$ unless the parameter space is appropriately restricted. Take, for example, the scaled student t log likelihood. The parameters must satisfy $s^{2}>0$ and $r>2$ or the likelihood cannot be calculated. To enforce these constraints we use constrained optimization methods. Most constraints can be written as either equality or inequality constraints on the parameters. We consider these two cases separately.

**Note (addendum).** Mathematical completion: Under the scale parameterization $(s^{2}, r)$ (`Definition (3.14 scaled Student t distribution)`) with density $p(x \mid r, s^{2}) = \frac{\Gamma((r+1)/2)}{\sqrt{\pi r s^{2}}\,\Gamma(r/2)}(1 + \frac{x^{2}}{r s^{2}})^{-(r+1)/2}$, the log-likelihood itself can in fact be evaluated smoothly for all $s^{2} > 0$ and *all* $r > 0$ (for example, $r = 1$ is the Cauchy likelihood); the stricter constraint $r > 2$ is required either to impose finite population variance $\operatorname{var}[X_{i}] = \frac{r}{r - 2}s^{2} < \infty$ (`Result (3.14 scaled Student t variance)`) as a model restriction or when reparameterizing the likelihood directly in terms of the variance $\sigma^{2} = \frac{r}{r - 2}s^{2} > 0$ as in `Example (12.9 scaled t reparameterization)`, where $s^{2} = \frac{r - 2}{r}\sigma^{2} > 0$ breaks down for $r \le 2$.

**Note.** Here s² is the scale and r is the degrees-of-freedom parameter. Section 12.9 returns to these two parameters. Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 628-628; manuscript p. 266.

---

### Example (12.8 concentrated gamma likelihood)

**Depends on:** Result (12.8 principle of nested minimization), Definition (12.8 concentrated criterion)

**Statement.**
For example take the gamma distribution. It has the negative log-likelihood

$$
f(\alpha, \beta)=n \log \Gamma(\alpha)+n \alpha \log (\beta)+(1-\alpha) \sum_{i=1}^{n} \log \left(X_{i}\right)+\sum_{i=1}^{n} \frac{X_{i}}{\beta} .
$$

The F.O.C. for $\beta$ is

$$
0=\frac{n \alpha}{\widehat{\beta}}-\sum_{i=1}^{n} \frac{X_{i}}{\widehat{\beta}^{2}}
$$

which has solution

$$
\widehat{\beta}(\alpha)=\frac{\bar{X}_{n}}{\alpha} .
$$

This is a simple algebraic expression. Substitute this into the negative log-likelihood to find the concentrated function

$$
f^{*}(\alpha)=f(\alpha, \widehat{\beta}(\alpha))=f\left(\alpha, \frac{\bar{X}_{n}}{\alpha}\right)=n \log \Gamma(\alpha)+n \alpha \log \left(\frac{\bar{X}_{n}}{\alpha}\right)+(1-\alpha) \sum_{i=1}^{n} \log \left(X_{i}\right)+n \alpha .
$$

The MLE $\widehat{\alpha}$ can be found by numerically minimizing $f^{*}(\alpha)$, which is a one-dimensional numerical search. Given $\widehat{\alpha}$ the MLE for $\beta$ is $\widehat{\beta}=\bar{X}_{n} / \widehat{\alpha}$.

**Note (addendum).** Mathematical completion: Assume $\alpha > 0$, $\beta > 0$, and $X_{i} > 0$ for all $i = 1, \dots, n$ (so $\bar{X}_{n} > 0$). First, although $\beta \mapsto f(\alpha, \beta)$ is nonconvex for $\beta > 2\bar{X}_{n}/\alpha$, $\frac{\partial}{\partial \beta}f(\alpha, \beta) = \frac{n\alpha}{\beta^{2}}(\beta - \frac{\bar{X}_{n}}{\alpha})$ is strictly negative on $(0, \bar{X}_{n}/\alpha)$ and strictly positive on $(\bar{X}_{n}/\alpha, \infty)$, proving that $\widehat{\beta}(\alpha) = \bar{X}_{n}/\alpha$ is the unique *global* minimizer on $(0, \infty)$ for every $\alpha > 0$. Second, setting $\Delta_{n} := \log\bar{X}_{n} - \frac{1}{n}\sum_{i=1}^{n}\log X_{i} \ge 0$ (non-negative by Jensen's inequality on the strictly concave function $\log$), the concentrated criterion $f^{*}(\alpha)$ on $(0, \infty)$ has $(f^{*})^{\prime}(\alpha) = n(\psi(\alpha) - \log\alpha + \Delta_{n})$ and $(f^{*})^{\prime\prime}(\alpha) = n(\psi_{1}(\alpha) - \alpha^{-1}) > 0$ (`Example (12.2 gamma likelihood derivatives)`), so $f^{*}(\alpha)$ is *globally strictly convex* on $(0, \infty)$. Since $\psi(\alpha) - \log\alpha = -\frac{1}{2\alpha} - \int_{0}^{\infty}\frac{t - \lfloor t \rfloor - 1/2}{(\alpha + t)^{2}}\,dt$ increases strictly from $-\infty$ (as $\alpha \downarrow 0$) to $0$ (as $\alpha \to \infty$), a finite MLE $(\widehat{\alpha}, \widehat{\beta}) \in (0, \infty)^{2}$ exists (and is unique) *if and only if* the $X_{i}$ are not all identical ($\Delta_{n} > 0$); if $X_{1} = \dots = X_{n} > 0$ ($\Delta_{n} = 0$, e.g., $n = 1$), $(f^{*})^{\prime}(\alpha) < 0$ for all $\alpha > 0$ and $\inf_{\alpha > 0}f^{*}(\alpha)$ is unattained as $\alpha \to \infty$.

**Note.** The sample mean is denoted by X̄ₙ. Section 3.17 introduces the gamma distribution. Section 12.8 Nested Minimization. Source passage: Ch_12/Ch_12.md, lines 734-758; manuscript p. 268.

---

### Example (12.9 scaled t reparameterization)

**Depends on:** Example (12.6 scaled t likelihood grid)

**Statement.**
Coefficient orthogonality can speed convergence and improve performance. A lack of orthogonality induces ridges into the criterion surface which can be very difficult for the optimization to solve. Iterations need to navigate down a ridge, which can be painfully slow when curved. In a regression setting we know that highly correlated regressors can often be rendered roughly orthogonal by taking differences.

In nonlinear models it can be more difficult to achieve orthogonality, but the rough guide is to aim to have coefficients which control different aspects of the problem. In the scaled student t example used in this section, part of the problem is that both the scale $s^{2}$ and degree of freedom parameter $r$ affect the variance of the observations. An alternative parameterization is to write the model as a function of the variance $\sigma^{2}$ and degree of freedom parameter. This likelihood appears to be a more complicated function of the parameters but they are also more orthogonal. Reparameterization in this case leads to a likelihood which is simpler to optimize.

**Note (addendum).** Mathematical completion: Reparameterizing from $(s^{2}, r)$ to variance $\sigma^{2} = \frac{r}{r - 2}s^{2}$ (`Result (3.14 scaled Student t variance)`) and $r$ defines a $C^{\infty}$ diffeomorphism $(s^{2}, r) \mapsto (\sigma^{2}, r)$ of $(0, \infty) \times (2, \infty)$ onto itself (requiring $r > 2$ so $\sigma^{2} < \infty$ and $s^{2} = \frac{r - 2}{r}\sigma^{2} > 0$). Analytically, per-observation Fisher information for the scaled Student $t$ satisfies $I_{s^{2}, s^{2}} = \frac{r}{2s^{4}(r + 3)}$, $I_{s^{2}, r} = -\frac{1}{s^{2}(r + 1)(r + 3)}$, and $I_{rr} = \frac{1}{4}(\psi_{1}(\frac{r}{2}) - \psi_{1}(\frac{r+1}{2})) - \frac{r + 5}{2r(r + 1)(r + 3)} = \frac{7}{2r^{4}} + O(r^{-5})$ as $r \to \infty$ (Lange et al. (1989)), so the normalized off-diagonal Fisher entry $\frac{I_{s^{2}, r}}{\sqrt{I_{s^{2}, s^{2}}I_{rr}}}$ approaches $-\frac{2}{\sqrt{7}} \approx -0.7559$ and the asymptotic correlation of $(\widehat{s}^{2}, \widehat{r})$ from $\boldsymbol{I}^{-1}$ approaches $+\frac{2}{\sqrt{7}} \approx +0.7559$ as $r \to \infty$ (explaining the strong positive ridge in Figure 12.4(a)). Under $s^{2} = \frac{r - 2}{r}\sigma^{2}$ ($\frac{\partial s^{2}}{\partial\sigma^{2}} = \frac{r - 2}{r}$, $\frac{\partial s^{2}}{\partial r} = \frac{2\sigma^{2}}{r^{2}}$), the Hessian/information transformation rule (Magnus and Neudecker (2019, Theorem 6.9)) cancels the leading $O(r^{-2})$ cross-term: $J_{\sigma^{2}, \sigma^{2}} = \frac{r}{2\sigma^{4}(r + 3)}$, $J_{\sigma^{2}, r} = \frac{3}{\sigma^{2}(r - 2)(r + 1)(r + 3)} = O(r^{-3})$, and $J_{rr} = \frac{3}{2r^{4}} + O(r^{-5})$, so the asymptotic correlation between $\widehat{\sigma}^{2}$ and $\widehat{r}$ decays at rate $-\frac{2\sqrt{3}}{r} + O(r^{-2}) \to 0$ as $r \to \infty$ (achieving asymptotic parameter orthogonality in the sense of Cox and Reid (1987) for moderate and large $r$, though coupling diverges as $r \downarrow 2$).

**Note.** Section 12.9 Tips and Tricks. Source passage: Ch_12/Ch_12.md, lines 770-772; manuscript p. 268-269.

**Note (references).** (1) Cox, David R. and Nancy Reid (1987): “Parameter orthogonality and approximate conditional inference,” *Journal of the Royal Statistical Society: Series B*, 49, 1-18. · [DOI 10.1111/j.2517-6161.1987.tb01422.x](https://doi.org/10.1111/j.2517-6161.1987.tb01422.x) (2) Lange, Kenneth L., Roderick J. A. Little, and Jeremy M. G. Taylor (1989): “Robust statistical modeling using the t distribution,” *Journal of the American Statistical Association*, 84, 881-896. · [DOI 10.1080/01621459.1989.10478852](https://doi.org/10.1080/01621459.1989.10478852) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Example (12.9 log variance and logit)

**Depends on:** none

**Statement.**
A possible alternative to constrained minimization is reparameterization. For example, if $\sigma^{2}>0$ we can reparameterize as $\theta=\log \sigma^{2}$. If $p \in[0,1]$ we can reparameterize as $\theta=\log (p /(1-p))$. This is generally not recommended. The reason is that the transformed criterion may be highly non-convex and more difficult to optimize. It is generally better to use as convex a criterion as possible and impose constraints using the interior point algorithm using standard constrained optimization software.

**Note (printed slip).** The passage writes p ∈ [0, 1] before applying the logit reparameterization θ = log(p/(1 − p)), which is defined and finite only on the open interval 0 < p < 1.

**Note (addendum).** Mathematical completion: Under a $C^{2}$ diffeomorphism $x = \psi(\theta)$ from $\mathbb{R}$ onto an open constraint interval (here $\sigma^{2} = e^{\theta} \in (0, \infty)$ or $p = (1 + e^{-\theta})^{-1} \in (0, 1)$), $\tilde{f}(\theta) := f(\psi(\theta))$ preserves interior global and local minimizers, whereas boundary minimizers (such as $p = 0$ or $p = 1$ in Binomial likelihoods with $0$ or $n$ successes) are sent to $\theta = \pm\infty$ where $\inf_{\theta \in \mathbb{R}}\tilde{f}(\theta)$ is unattained. For second-order geometry, the Hessian chain rule $(\tilde{f})^{\prime\prime}(\theta) = f^{\prime\prime}(\psi(\theta))(\psi^{\prime}(\theta))^{2} + f^{\prime}(\psi(\theta))\psi^{\prime\prime}(\theta)$ (Magnus and Neudecker (2019, Theorem 6.8)) preserves strict positive curvature at stationary points ($f^{\prime}(\psi(\theta_{0})) = 0$), but away from $\theta_{0}$ the nonlinear curvature term $f^{\prime}(\psi(\theta))\psi^{\prime\prime}(\theta)$ can destroy convexity and flatten gradients in the tails — for instance, convex $f(\sigma^{2}) = (\sigma^{2} - 1)^{2}$ becomes $\tilde{f}(\theta) = (e^{\theta} - 1)^{2}$, which is strictly concave for all $\theta < -\log 2$ (note, however, that for a Binomial negative log-likelihood $-k\log p - (n - k)\log(1 - p)$ with $0 < k < n$, the canonical exponential-family logit parameter $\theta = \log(p/(1 - p))$ actually yields the globally strictly convex criterion $-k\theta + n\log(1 + e^{\theta})$).

**Note.** Section 12.9 Tips and Tricks. Source passage: Ch_12/Ch_12.md, lines 774-774; manuscript p. 269.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
