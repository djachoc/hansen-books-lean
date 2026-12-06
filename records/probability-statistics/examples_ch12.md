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
    f\left(\mu, \sigma^{2}\right)=\frac{n}{2} \log (2 \pi)+\frac{n}{2} \log \sigma^{2}+\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}}{2 \sigma^{2}} .
$$

We can calculate that the gradient is

$$
    g\left(\mu, \sigma^{2}\right)=\binom{\frac{\partial}{\partial \mu} f\left(\mu, \sigma^{2}\right)}{\frac{\partial}{\partial \sigma^{2}} f\left(\mu, \sigma^{2}\right)}=\binom{-\frac{1}{\sigma^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)}{\frac{n}{2 \sigma^{2}}-\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}}
$$

and the Hessian is

$$
    \begin{aligned}
    𝑯\left(\mu, \sigma^{2}\right) & =\left(\begin{array}{cc}
    \frac{\partial^{2}}{\partial \mu^{2}} f\left(\mu, \sigma^{2}\right) & \frac{\partial^{2}}{\partial \mu \partial \sigma^{2}} f\left(\mu, \sigma^{2}\right) \cr
    \frac{\partial^{2}}{\partial \sigma^{2} \partial \mu} f\left(\mu, \sigma^{2}\right) & \frac{\partial}{\partial\left(\sigma^{2}\right)^{2}} f\left(\mu, \sigma^{2}\right)
    \end{array}\right) \cr
    & =\left(\begin{array}{cc}
    {\frac{n}{\sigma^{2}}}^{2} & \frac{1}{\sigma 4} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right) \cr
    \frac{1}{\sigma^{4}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right) & -\frac{n}{2 \sigma^{4}}+\frac{1}{\sigma^{6}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}
    \end{array}\right) .
    \end{aligned}
$$

These can be directly calculated.

**Note (printed slip).** The lower-right operator prints a single ∂ in the numerator where the Hessian requires ∂².

**Note (printed slip).** The upper-left entry squares the entire fraction n/σ², although differentiating the printed gradient gives n/σ².

**Note (printed slip).** The upper-right denominator prints σ followed by a baseline 4 where the symmetric entry uses σ to the fourth power.

**Note (addendum).** Mathematical completion: The normal negative log-likelihood $f(\mu, \sigma^{2})$ (cf. `Definition (3.12 normal distribution)` and `Procedure (10.6 maximum likelihood estimation)`) is defined and $C^{\infty}$ on the open half-plane $\Theta = ℝ \times (0, \infty)$ ($\sigma^{2} \gt 0$). Even after correcting the three printed slips in $𝑯(\mu, \sigma^{2})$, $f(\mu, \sigma^{2})$ is not globally convex on $\Theta$: whenever $\sigma^{2} \gt \frac{2}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2}$, the $(2, 2)$ entry $H _ {22}(\mu, \sigma^{2}) = -\frac{n}{2\sigma^{4}} + \frac{1}{\sigma^{6}}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2}$ is strictly negative, so $𝑯(\mu, \sigma^{2})$ is indefinite. However, provided the sample is not constant ($\widehat{\sigma}^{2} := \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \gt 0$), $g(\mu, \sigma^{2}) = 0$ has the unique stationary point $(\widehat{\mu}, \widehat{\sigma}^{2}) = (\bar{X} _ {n}, \widehat{\sigma}^{2}) \in \Theta$, at which the corrected Hessian $𝑯(\widehat{\mu}, \widehat{\sigma}^{2}) = \mathop{\mathrm{diag}}\nolimits(n/\widehat{\sigma}^{2},\thinspace n/(2\widehat{\sigma}^{4})) \gt 0$ is symmetric positive definite (Magnus and Neudecker (2019, Theorem 7.4)), and profiling over $\mu$ and $\sigma^{2}$ (`Result (12.8 principle of nested minimization)`) — or reparameterizing into natural exponential-family parameters $(\eta _ {1}, \eta _ {2}) = (\mu/\sigma^{2}, -1/(2\sigma^{2})) \in ℝ \times (-\infty, 0)$, under which the negative log-likelihood is globally strictly convex — confirms that $(\widehat{\mu}, \widehat{\sigma}^{2})$ is the unique global minimizer on $\Theta$.

**Note.** The observations are X₁ through Xₙ. Section 3.12 introduces the normal model with mean μ and variance σ². Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 42-69; manuscript p. 250.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Example (12.2 gamma likelihood derivatives)

**Depends on:** Definition (12.2 gradient), Definition (12.2 Hessian)

**Statement.**
As another example, take the gamma distribution. It has negative log-likelihood

$$
    f(\alpha, \beta)=n \log \Gamma(\alpha)+n \alpha \log (\beta)+(1-\alpha) \sum _ {i=1}^{n} \log \left(X _ {i}\right)+\sum _ {i=1}^{n} \frac{X _ {i}}{\beta} .
$$

The gradient is

$$
    g(\alpha, \beta)=\binom{\frac{\partial}{\partial \alpha} f(\alpha, \beta)}{\frac{\partial}{\partial \beta} f(\alpha, \beta)}=\binom{n \frac{d}{d \alpha} \log \Gamma(\alpha)+n \log (\beta)-\sum _ {i=1}^{n} \log \left(X _ {i}\right)}{\frac{n \alpha}{\beta}-\frac{1}{\beta^{2}} \sum _ {i=1}^{n} X _ {i}} .
$$

The Hessian is

$$
    𝑯(\alpha, \beta)=\left(\begin{array}{cc}
    \frac{\partial^{2}}{\partial \alpha^{2}} f(\alpha, \beta) & \frac{\partial^{2}}{\partial \alpha \partial \beta} f(\alpha, \beta) \cr
    \frac{\partial^{2}}{\partial \beta \partial \alpha} f(\alpha, \beta) & \frac{\partial}{\partial \beta^{2}} f(\alpha, \beta)
    \end{array}\right)=\left(\begin{array}{cc}
    n \frac{d^{2}}{d \alpha^{2}} \log \Gamma(\alpha) & \frac{n}{\beta} \cr
    \frac{n}{\beta} & -\frac{n \alpha}{\beta^{2}}+\frac{2}{\beta^{3}} \sum _ {i=1}^{n} X _ {i}
    \end{array}\right) .
$$

Notice that these expressions depend on $\log \Gamma(\alpha)$, its derivative, and second derivative. (The first and second derivatives of $\log \Gamma(\alpha)$ are known as the **digamma** and **trigamma** functions). None are available in closed form. However, all have been studied in numerical analysis so algorithms are coded for numerical computation. This means that the above gradient and Hessian formulas are straightforward to code. The reason this is worth mentioning at this point is that just because a symbol can be written does not mean that it is numerically convenient for computation. It may be, or may not be.

**Note (printed slip).** The lower-right operator prints ∂ over ∂β² where the second derivative on the right calls for ∂² in the numerator.

**Note (addendum).** Mathematical completion: Note first a parameterization change relative to `Definition (3.17 gamma distribution)`: here ${\beta \gt 0}$ denotes the *scale* parameter (density $\frac{1}{\Gamma(\alpha)\beta^{\alpha}}x^{\alpha-1}e^{-x/\beta}$, replacing the rate parameter $\beta$ of Section 3.17 by $1/\beta$), and well-posedness and $C^{\infty}$ smoothness of $f(\alpha, \beta)$ require $(\alpha, \beta) \in (0, \infty)^{2}$ and $X _ {i} \gt 0$ for all $i = 1, \dots, n$. Differentiating Weierstrass's series for the digamma function $\psi(\alpha) := \frac{d}{d\alpha}\log\Gamma(\alpha)$ term-by-term shows that the trigamma function $\psi _ {1}(\alpha) := \frac{d^{2}}{d\alpha^{2}}\log\Gamma(\alpha) = \sum _ {k=0}^{\infty}(\alpha + k)^{-2}$ satisfies the strict telescoping lower bound $\psi _ {1}(\alpha) \gt \sum _ {k=0}^{\infty}\frac{1}{(\alpha + k)(\alpha + k + 1)} = \frac{1}{\alpha} \gt 0$ for all ${\alpha \gt 0}$. Nevertheless, $f(\alpha, \beta)$ is not globally convex on $(0, \infty)^{2}$ because $H _ {22}(\alpha, \beta) = -\frac{n\alpha}{\beta^{2}} + \frac{2}{\beta^{3}}\sum _ {i=1}^{n}X _ {i} \lt 0$ whenever $\beta \gt 2\bar{X} _ {n}/\alpha$. Along the profile curve $\widehat{\beta}(\alpha) = \bar{X} _ {n}/\alpha$, however, $H _ {11}(\alpha, \widehat{\beta}(\alpha)) = n\psi _ {1}(\alpha) \gt 0$, $H _ {22}(\alpha, \widehat{\beta}(\alpha)) = n\alpha^{3}/\bar{X} _ {n}^{2} \gt 0$, and $\det 𝑯(\alpha, \widehat{\beta}(\alpha)) = \frac{n^{2}\alpha^{2}}{\bar{X} _ {n}^{2}}(\alpha\psi _ {1}(\alpha) - 1) \gt 0$, so $𝑯$ is strictly positive definite at every point satisfying the $\beta$ first-order condition.

**Note.** Section 3.17 introduces the gamma model. Here α and β are its shape and scale, and the sample consists of the Xᵢ in the likelihood. Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 71-95; manuscript p. 250-251.

---

### Example (12.3 Newton root iterations)

**Depends on:** Procedure (12.3 Newton root finding)

**Statement.**
To illustrate consider the function $f(x)=x^{-1 / 2} \exp (x)-2^{-1 / 2} \exp (2)$ which has root $x _ {0}=2$. Figure 12.1(a) displays the function on the interval [1, 4] with the solid line. A Newton sequence is displayed by the marked points and arrows. The starting point is $x _ {1}=4$ and is marked as "1". The arrow from 1 shows the calculated derivative vector. The projected root is $x _ {2}=3.1$ and is marked as "2". The arrow from 2 shows the derivative vector. The projected root is $x _ {3}=2.4$ and is marked as "3". This continues to $x _ {4}=2.06$ and $x _ {5}=2.00$. The root is marked with the open circle In this example the algorithm converges in 5 iterations, which requires 10 function evaluations (5 function and 5 derivative calls).

**Note (addendum).** Mathematical completion: On its natural domain $(0, \infty)$, $f(x) = x^{-1/2}e^{x} - 2^{-1/2}e^{2}$ has $f^{\prime}(x) = x^{-1/2}e^{x}(1 - \frac{1}{2x})$ and $f^{\prime\prime}(x) = x^{-1/2}e^{x}((1 - \frac{1}{2x})^{2} + \frac{1}{2x^{2}}) \gt 0$, so $f$ is strictly convex on $(0, \infty)$ rather than globally monotonic (it decreases strictly on $(0, 1/2]$ and has a second root at $x \approx 0.03965$). Restricted to $[1, 4]$, however, $f^{\prime}(x) \gt 0$, $f^{\prime\prime}(x) \gt 0$, and $f(4)f^{\prime\prime}(4) \gt 0$, so the Fourier–Darboux condition (`Procedure (12.3 Newton root finding)`) guarantees strictly decreasing quadratic convergence $x _ {1} = 4 \gt x _ {2} \approx 3.0759 \gt x _ {3} \approx 2.3867 \gt x _ {4} \approx 2.0604 \gt x _ {5} \approx 2.0016 \gt x _ {6} \approx 2.000001 \downarrow 2$ (note that reaching $x _ {5}$ from $x _ {1}$ is ${4}$ Newton update steps using ${4}$ derivative calls and ${5}$ function calls if $f(x _ {5})$ is checked, whereas ${5}$ update steps reach $x _ {6}$).

**Note.** Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 210-210; manuscript p. 254.

---

### Example (12.3 bisection brackets)

**Depends on:** Procedure (12.3 bisection), Example (12.3 Newton root iterations)

**Statement.**
Figure 12.1(b) illustrates the bisection method. The initial bracket is [1,4]. The line segment joining these points is drawn in with midpoint $c=2.5$ marked. The arrow marks $f(c)$. Since $f(c)\gt0$ the bracket is reset as [1,2.5]. The line segment joining this points is drawn with midpoint 1.75 marked as " $d$ ". We find $f(d)\lt0$ so the bracket is reset as [1.75, 2.5]. The following line segment is drawn with midpoint 2.12 marked as " $e$ ". We find $f(e)\gt0$ so the bracket is reset as [1.75,2.12]. The subsequent brackets are [1.94,2.12], [1.94,2.03], [1.98,2.03], [1.98,2.01], and [2.00,2.01]. (These brackets are not marked on the graph as it becomes too cluttered.) Convergence within 0.01 accuracy occurs at the ninth function evaluation. Each iteration reduces the bracket by exactly one-half.

**Note (addendum).** Mathematical completion: On $[1, 4]$, $f(x) = x^{-1/2}e^{x} - 2^{-1/2}e^{2}$ is continuous with $f(1) = e - 2^{-1/2}e^{2} \approx -2.5066 \lt 0 \lt 22.0742 \approx f(4)$. Starting from length $b - a = 3$, the eight listed bracket updates correspond to $N = 1, \dots, 8$ midpoint evaluations, ending at the exact dyadic interval $[511/256, 514/256] = [1.99609375, 2.0078125]$ (which rounds to $[2.00, 2.01]$; its exact bracket width is $3/2^{8} \approx 0.01172 \gt 0.01$, though its midpoint $1025/512 \approx 2.00195$ already has worst-case root error $3/2^{9} \approx 0.00586 \lt 0.01$). A ninth midpoint evaluation ($N = 9$, which is the ${11}\text{th}$ function call if $f(1)$ and $f(4)$ are also counted) gives $[511/256, 1025/512]$ with exact bracket width $3/512 \approx 0.00586 \lt 0.01$.

**Note.** The function being bisected is specified in the Newton example for Figure 12.1(a). Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 218-218; manuscript p. 254.

---

### Example (12.4 Newton minimization iterations)

**Depends on:** Procedure (12.4 scalar Newton minimization)

**Statement.**
To illustrate, consider the function $f(x)=-\log (x)+x / 2$ which has the minimizer $x _ {0}=2$. The function was evaluated on the interval [0.1, 4] and is displayed in Figure 12.2(a) with the solid line. The Newton iteration sequence is displayed by the marked points and arrows, using the starting value $x _ {1}=0.1$. The derivatives are $f^{\prime}(x)=-x^{-1}+1 / 2$ and $f^{\prime \prime}(x)=x^{-2}$. Thus the updating rule is

$$
    x _ {i+1}=2 x _ {i}-\frac{x _ {i}^{2}}{2} .
$$

This produces the iteration sequence $x _ {2}=0.195, x _ {3}=0.37, x _ {4}=0.67, x _ {5}=1.12, x _ {6}=1.61, x _ {7}=1.92$, and $x _ {8}=2.00$, which is the minimum, marked with the open circle. Since each iteration requires 3 function calls this requires $N=24$ function evaluations.

**Note (addendum).** Mathematical completion: On $(0, \infty)$, $f(x) = -\log(x) + x/2$ is globally strictly convex ($f^{\prime\prime}(x) = x^{-2} \gt 0$) with unique minimizer $x _ {0} = 2$, and the Newton update $x _ {i+1} = 2x _ {i} - x _ {i}^{2}/2$ obeys the exact quadratic error recursion $2 - x _ {i+1} = \frac{1}{2}(2 - x _ {i})^{2}$, equivalently $x _ {i} = 2(1 - (1 - x _ {1}/2)^{2^{i-1}})$ so long as $x _ {i} \gt 0$. This identity shows that undamped Newton converges to ${2}$ if and only if $x _ {1} \in (0, 4)$: even on the plotted interval $[0.1, 4]$, starting at the right endpoint $x _ {1} = 4$ gives $x _ {2} = 0 \notin (0, \infty)$ (where $\log x$ is undefined), and any $x _ {1} \gt 4$ jumps to $x _ {2} \lt 0$ outside the domain in one step. From $x _ {1} = 0.1$, ${7}$ update steps reach $x _ {8} = 2(1 - 0.95^{128}) \approx 1.9972$ (the stated ${24}$ calls count evaluating all three of $(f, f^{\prime}, f^{\prime\prime})$ at $x _ {1}, \dots, x _ {8}$, though the pure update formula itself uses only $f^{\prime}$ and $f^{\prime\prime}$).

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 281-287; manuscript p. 256.

---

### Example (12.4 golden-section brackets)

**Depends on:** Procedure (12.4 golden-section search), Example (12.4 Newton minimization iterations), Result (12.4 golden-section bracket length)

**Statement.**
To illustrate, Figure 12.2(b) shows the golden section iteration sequence starting with the bracket [0.1,4] marked with " $a$ " and " $b$ ". We sketched a dotted line between $f(a)$ and $f(b)$, calculated the intermediate points $c=1.6$ and $d=2.5$, marked on the line, and computed $f(c)$ and $f(d)$, marked with the arrows. Since $f(c)\lt f(d)$ (slightly) we move the right endpoint to $d$, obtaining the bracket $[a, d]=[0.1,2.5]$. We sketched a dotted line between $f(a)$ and $f(d)$ and calculated the new intermediate point $e=1.0$, labeled " $e$ ", with an arrow to $f(e)$. Since $f(e)\gt f(c)$ we move the left endpoint to $e$, obtaining the bracket $[e, d]=[1.0,2.5]$. We sketched a dotted line between $f(e)$ and $f(d)$, calculated the intermediate point $f=1.9$. Since $f(c)\gt f(f)$ we move the left endpoint to $c$, obtaining the bracket $[c, d]=[1.6,2.5]$. Each iteration reduces the bracket length by 38\%. By 16 iterations the bracket is [1.99,2.00] with length less than 0.01 . This search required $N=16$ function evaluations.

**Note (addendum).** Mathematical completion: On $[0.1, 4]$, $f(x) = -\log(x) + x/2$ is strictly unimodal since $f^{\prime}(x) = -x^{-1} + 1/2 \lt 0$ on $[0.1, 2)$ and $f^{\prime}(x) \gt 0$ on $(2, 4]$, with $f(0.1) \approx 2.3526 \gt f(c _ {0}) \approx 0.3313$ and $f(d _ {0}) \approx 0.3348 \lt f(4) \approx 0.6137$ at $c _ {0} \approx 1.5897, d _ {0} \approx 2.5103$. Distinguishing bracket-reduction iterations $N$ from function calls ($N + 2$ interior calls, or $N + 4$ if $f(0.1)$ and $f(4)$ are evaluated in step 2): starting from width ${3.9}$, width first falls below ${0.01}$ at $N = 13$ reductions ($3.9\varphi^{-13} \approx 0.00749$, bracket $[1.9973, 2.0047]$, ${15}$ interior calls); ${16}$ interior calls ($N = 14$ reductions) yield $[1.9973, 2.0019]$ of width ${0.00463}$; and $N = 16$ reductions (${18}$ interior calls) yield $[1.9990, 2.0008]$ of width $3.9\varphi^{-16} \approx 0.00177$.

**Note.** The criterion and interval for Figure 12.2 are specified in the Newton example in this section. Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 352-352; manuscript p. 257.

---

### Example (12.5 multiple local minima)

**Depends on:** Procedure (12.4 scalar Newton minimization), Procedure (12.4 golden-section search)

**Statement.**
*[Figure 12.3: image not reproduced; see manuscript p. 258.]*

Figure 12.3: Multiple Local Minima

The problem of multiple local minima is illustrated by Figure 12.3. Displayed is a $\text{function}{ }^{2}$ $f(x)$ with a local minimum at $x _ {1}=-0.5$ and a global minimum at $x _ {0} \simeq 1$. The Newton and golden section methods can converge to either $x _ {1}$ or $x _ {0}$ depending on the starting value and other idiosyncratic choices. If the iteration sequence converges to $x _ {1}$ a user can mistakenly believe that the function has been minimized.

${ }^{2}$ The function is $f(x)=-\phi(x+1 / 2)-\phi(6 x-6)$.

**Note (addendum).** Mathematical completion: Using $\phi^{\prime}(z) = -z\phi(z)$ for the standard normal density $\phi(z) = (2\pi)^{-1/2}e^{-z^{2}/2}$ (`Definition (3.12 normal distribution)`), the derivative $f^{\prime}(x) = (x + 1/2)\phi(x + 1/2) + 36(x - 1)\phi(6x - 6)$ vanishes at exactly three points on $ℝ$: a strict local minimizer near $-0.5$ (analytically $x _ {1} \approx -0.5 + 1.39 \times 10^{-16}$, since $f^{\prime}(-0.5) = -54\phi(9) \approx -5.55 \times 10^{-17} \ne 0$, with $f(x _ {1}) \approx -0.39894$ and $f^{\prime\prime}(x _ {1}) \approx 0.39894 \gt 0$), an intervening strict local maximizer at $x _ {\max} \approx 0.57637$ ($f(x _ {\max}) \approx -0.23930$, $f^{\prime\prime}(x _ {\max}) \approx -3.1368 \lt 0$) that separates the basins of attraction, and the unique strict global minimizer at $x _ {0} \approx 0.98627$ ($f(x _ {0}) \approx -0.52979 \lt f(x _ {1})$, $f^{\prime\prime}(x _ {0}) \approx 14.0564 \gt 0$, with $\lim _ {\vert x\vert \to \infty}f(x) = 0$ confirming global optimality).

**Note.** The source gives the function in footnote 2. Section 3.12 uses φ for the standard normal density. Section 12.5 Failures of Minimization. Source passage: Ch_12/Ch_12.md, lines 360-362, 368-368, 823-823; manuscript p. 258.

---

### Example (12.6 scaled t likelihood grid)

**Depends on:** Procedure (12.6 multidimensional grid search)

**Statement.**
To illustrate, Figure 12.4(a) displays a scaled student t negative log-likelihood function as a function of the degrees of freedom parameter $r$ and scale parameter $v$. The data are demeaned log wages for Hispanic women with 10 to 15 years of work experience $(n=511)$. This model nests the log normal distribution. By demeaning the series we eliminate the location parameter so we focus on an easy-to-display two-dimensional problem. Figure 12.4(a) displays a contour plot of the negative log-likelihood function for $r \in[2.1,20]$ and $v \in[.1, .7]$, with steps of 0.2 for $r$ and 0.001 for $v$. The number of gridpoints in the two dimensions are 90 and 401 respectively, with a total of 36,090 gridpoints calculated. (A simpler array of 1800 gridpoints are displayed in the figure by the dots.) The global minimum found by grid search is $\widehat{r}=5.4$ and $\widehat{v}=.211$, and is shown at the center of the contour sets.

**Note (addendum).** The text states the scale range [.1, .7] with step 0.001 and 401 scale gridpoints (36,090 total); [.1, .7] at step 0.001 has 601 points, whereas Figure 12.4(a) plots v over [0.1, 0.5], which gives 401 points.

**Note (addendum).** Mathematical completion: Modeling the demeaned log-wage observations $X _ {1}, \dots, X _ {n}$ as $X _ {i} = v T _ {i}$ with $T _ {i} \sim t _ {r}$ (`Definition (3.14 scaled Student t distribution)`) yields the negative log-likelihood $f(r, v) = -n\log\Gamma(\frac{r+1}{2}) + n\log\Gamma(\frac{r}{2}) + \frac{n}{2}\log(\pi r) + n\log v + \frac{r+1}{2}\sum _ {i=1}^{n}\log(1 + \frac{X _ {i}^{2}}{rv^{2}})$, which is $C^{\infty}$ and finite on all of $(r, v) \in (0, \infty)^{2}$ (restricting the grid to $r \ge 2.1 \gt 2$ imposes finite variance $\mathop{\mathrm{var}}\nolimits[X _ {i}] = \frac{r}{r - 2}v^{2}$ from `Result (3.14 scaled Student t variance)`, not domain existence of the likelihood). Also, the normal distribution $\mathrm{N}(0, v^{2})$ for log wages (log-normal raw wages) is nested on the boundary as $r \to \infty$ rather than at a finite $r \in (0, \infty)$, since Stirling's formula and $(1 + \frac{x^{2}}{rv^{2}})^{-(r+1)/2} \to e^{-x^{2}/(2v^{2})}$ give $\lim _ {r \to \infty}f(r, v) = \frac{n}{2}\log(2\pi) + n\log v + \frac{1}{2v^{2}}\sum _ {i=1}^{n}X _ {i}^{2}$.

**Note.** Section 3.14 introduces the Student t distribution. The grid in this passage varies degrees of freedom r and scale v. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 384-384; manuscript p. 259.

---

### Example (12.6 steepest descent directions)

**Depends on:** Procedure (12.6 steepest descent), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.4(b) displays the gradients $g _ {i}$ of the scaled student t negative log likelihood from nine starting values, with each gradient normalized to have the same length, and each is displayed by an arrow. In this example the gradients have the unusual property that they are nearly vertical, implying that a steepest descent iteration will tend to move mostly the scale parameter $v$ and only minimally $r$. Consequently (in this example) steepest descent will have difficulty finding the minimum.

**Note (addendum).** Mathematical completion: Steepest descent steps in the negative gradient direction $-g _ {i}/\Vert g _ {i}\Vert _ {2}$ (orthogonal to the contour lines of $f(r, v){}$). Here $\vert\frac{\partial f}{\partial v}\vert \gg \vert\frac{\partial f}{\partial r}\vert$ because $v \in [0.1, 0.5]$ has a much smaller numerical scale than $r \in [2.1, 20]$ and, for moderate-to-large $r$, the $t _ {r}$ log-likelihood varies like $O(r^{-1})$ so $\frac{\partial f}{\partial r} = O(r^{-2})$ while $\frac{\partial f}{\partial v} = O(n/v)$. Because Euclidean steepest descent is not invariant under affine coordinate rescaling, the resulting large spectral condition number $\kappa _ {2}(𝑯) = \lambda _ {\max}(𝑯)/\lambda _ {\min}(𝑯) \gg 1$ (Horn and Johnson (2012, Section 5.8)) produces a Kantorovich contraction factor $(\frac{\kappa _ {2} - 1}{\kappa _ {2} + 1})^{2}$ close to ${1}$ and severe orthogonal zigzagging across the narrow $v$-valley.

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 414-414; manuscript p. 260.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (12.6 modified Newton directions)

**Depends on:** Procedure (12.6 Newton eigenvalue modification), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.5(a) displays the Newton direction vectors $d _ {i}$ for the negative scaled student t log likelihood from the same nine starting values as in Figure 12.4(b), with each gradient normalized to have the same length and displayed as an arrow. For four of the nine points the Hessian is not positive definite so the arrows (the light ones) point away from the global minimum. Making the eigenvalue correction described above the modified Newton directions for these four starting values are displayed using the heavy arrow. All four point towards the global maximum. What happens is that if the unmodified Hessian is used Newton iteration will not converge for many starting values (in this example) but modified Newton iteration converges for the starting values shown.

**Note (printed slip).** The text says “global maximum” for the corrected arrows pointing toward the minimum of the negative log likelihood in panel (a).

**Note (addendum).** Mathematical completion: In Figure 12.5(a) the plotted arrows normalize the Newton step vectors $-d _ {i}/\Vert d _ {i}\Vert _ {2}$ (rather than the raw gradients $g _ {i}$). Writing $𝑯 _ {i} = \sum _ {k=1}^{m}\lambda _ {k}q _ {k}q _ {k}^{\prime}$ in an orthonormal eigenbasis (Horn and Johnson (2012, Theorem 4.1.5)), the unmodified step $-d _ {i} = -\sum _ {k=1}^{m}\lambda _ {k}^{-1}(q _ {k}^{\prime}g _ {i})q _ {k}$ reverses sign along every eigendirection with $\lambda _ {k} \lt 0$ (pointing uphill toward saddle points or local maxima so $g _ {i}^{\prime}(-d _ {i})$ can be positive), whereas whenever $\lambda _ {k} \ne 0$ and $g _ {i} \ne 0$, the modified step $-𝑯 _ {i}^{\ast-1}g _ {i} = -\sum _ {k=1}^{m}\vert\lambda _ {k}\vert^{-1}(q _ {k}^{\prime}g _ {i})q _ {k}$ satisfies $g _ {i}^{\prime}(-𝑯 _ {i}^{\ast-1}g _ {i}) = -\sum _ {k=1}^{m}\vert\lambda _ {k}\vert^{-1}(q _ {k}^{\prime}g _ {i})^{2} \lt 0$, guaranteeing a local descent direction at every non-stationary point.

**Note.** The example uses the wage sample and the starting points of Figure 12.4(b). Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 496-496; manuscript p. 262.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (12.6 trust-region iterations)

**Depends on:** Procedure (12.6 trust-region size update), Example (12.6 scaled t likelihood grid), Procedure (12.4 backtracking)

**Statement.**
To illustrate, Figure 12.5(b) displays a trust region convergence sequence using the negative scaled student t log likelihood from a difficult starting value ( $r=18, v=0.15$ ) where the log-likelihood is highly non-convex. We set the scaling matrix $𝑫$ so that the trust regions have similar scales with respect to the displayed graph, and set the initial trust region constant so that the radius corresponds to one unit in $r$. The trust regions are shown by the circles, with arrows indicating the iteration steps. The iteration sequence moves in the direction of steepest descent, and the trust region constant doubles with each iteration for five iterations until the iteration is close to the global optimum. The first five iterations are constrained with the minimum obtained on the boundary of the trust region. The sixth iteration is an interior solution, with the step selected by backtracking with $\alpha=1 / 8$. The final two iterations are regular Newton steps. The global minimum is found at the eighth iteration.

**Note (addendum).** Mathematical completion: On the initial strongly constrained steps where $\alpha _ {i} \gg \Vert 𝑫^{-1/2}𝑯 _ {i}𝑫^{-1/2}\Vert _ {\mathrm{op}}$, expanding $(𝑰 _ {m} + \alpha _ {i}^{-1}𝑫^{-1}𝑯 _ {i})^{-1}$ shows that the trust-region step $p _ {i} = -(𝑯 _ {i} + \alpha _ {i}𝑫)^{-1}g _ {i} = -\alpha _ {i}^{-1}𝑫^{-1}g _ {i} + O(\alpha _ {i}^{-2})$ aligns closely with the $𝑫$-scaled steepest-descent direction $-𝑫^{-1}g _ {i}$ (which appears as Euclidean steepest descent in the rescaled plot coordinates where the $𝑫$-ellipses (12.5) are circles). Note also that selecting step 6 via backtracking ($\alpha = 1/8$) reflects a hybrid trust-region/line-search implementation, since a pure trust-region algorithm (`Procedure (12.6 trust-region size update)`) handles an over-stepping interior Newton candidate by rejecting the candidate and shrinking $\Delta _ {i}$.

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
In many cases the function cannot literally be calculated for all values of $\theta$ unless the parameter space is appropriately restricted. Take, for example, the scaled student t log likelihood. The parameters must satisfy $s^{2}\gt0$ and $r\gt2$ or the likelihood cannot be calculated. To enforce these constraints we use constrained optimization methods. Most constraints can be written as either equality or inequality constraints on the parameters. We consider these two cases separately.

**Note (addendum).** Mathematical completion: Under the scale parameterization $(s^{2}, r)$ (`Definition (3.14 scaled Student t distribution)`) with density $p(x \mid r, s^{2}) = \frac{\Gamma((r+1)/2)}{\sqrt{\pi r s^{2}}\thinspace\Gamma(r/2)}(1 + \frac{x^{2}}{r s^{2}})^{-(r+1)/2}$, the log-likelihood itself can in fact be evaluated smoothly for all $s^{2} \gt 0$ and *all* $r \gt 0$ (for example, $r = 1$ is the Cauchy likelihood); the stricter constraint $r \gt 2$ is required either to impose finite population variance $\mathop{\mathrm{var}}\nolimits[X _ {i}] = \frac{r}{r - 2}s^{2} \lt \infty$ (`Result (3.14 scaled Student t variance)`) as a model restriction or when reparameterizing the likelihood directly in terms of the variance $\sigma^{2} = \frac{r}{r - 2}s^{2} \gt 0$ as in `Example (12.9 scaled t reparameterization)`, where $s^{2} = \frac{r - 2}{r}\sigma^{2} \gt 0$ breaks down for $r \le 2$.

**Note.** Here s² is the scale and r is the degrees-of-freedom parameter. Section 12.9 returns to these two parameters. Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 628-628; manuscript p. 266.

---

### Example (12.8 concentrated gamma likelihood)

**Depends on:** Result (12.8 principle of nested minimization), Definition (12.8 concentrated criterion)

**Statement.**
For example take the gamma distribution. It has the negative log-likelihood

$$
    f(\alpha, \beta)=n \log \Gamma(\alpha)+n \alpha \log (\beta)+(1-\alpha) \sum _ {i=1}^{n} \log \left(X _ {i}\right)+\sum _ {i=1}^{n} \frac{X _ {i}}{\beta} .
$$

The F.O.C. for $\beta$ is

$$
    0=\frac{n \alpha}{\widehat{\beta}}-\sum _ {i=1}^{n} \frac{X _ {i}}{\widehat{\beta}^{2}}
$$

which has solution

$$
    \widehat{\beta}(\alpha)=\frac{\bar{X} _ {n}}{\alpha} .
$$

This is a simple algebraic expression. Substitute this into the negative log-likelihood to find the concentrated function

$$
    f^{\ast}(\alpha)=f(\alpha, \widehat{\beta}(\alpha))=f\left(\alpha, \frac{\bar{X} _ {n}}{\alpha}\right)=n \log \Gamma(\alpha)+n \alpha \log \left(\frac{\bar{X} _ {n}}{\alpha}\right)+(1-\alpha) \sum _ {i=1}^{n} \log \left(X _ {i}\right)+n \alpha .
$$

The MLE $\widehat{\alpha}$ can be found by numerically minimizing $f^{\ast}(\alpha)$, which is a one-dimensional numerical search. Given $\widehat{\alpha}$ the MLE for $\beta$ is $\widehat{\beta}=\bar{X} _ {n} / \widehat{\alpha}$.

**Note (addendum).** Mathematical completion: Assume ${\alpha \gt 0}$, ${\beta \gt 0}$, and $X _ {i} \gt 0$ for all $i = 1, \dots, n$ (so $\bar{X} _ {n} \gt 0$). First, although $\beta \mapsto f(\alpha, \beta)$ is nonconvex for $\beta \gt 2\bar{X} _ {n}/\alpha$, $\frac{\partial}{\partial \beta}f(\alpha, \beta) = \frac{n\alpha}{\beta^{2}}(\beta - \frac{\bar{X} _ {n}}{\alpha})$ is strictly negative on $(0, \bar{X} _ {n}/\alpha)$ and strictly positive on $(\bar{X} _ {n}/\alpha, \infty)$, proving that $\widehat{\beta}(\alpha) = \bar{X} _ {n}/\alpha$ is the unique *global* minimizer on $(0, \infty)$ for every ${\alpha \gt 0}$. Second, setting $\Delta _ {n} := \log\bar{X} _ {n} - \frac{1}{n}\sum _ {i=1}^{n}\log X _ {i} \ge 0$ (non-negative by Jensen's inequality on the strictly concave function $\log$), the concentrated criterion $f^{\ast}(\alpha)$ on $(0, \infty)$ has $(f^{\ast})^{\prime}(\alpha) = n(\psi(\alpha) - \log\alpha + \Delta _ {n})$ and $(f^{\ast})^{\prime\prime}(\alpha) = n(\psi _ {1}(\alpha) - \alpha^{-1}) \gt 0$ (`Example (12.2 gamma likelihood derivatives)`), so $f^{\ast}(\alpha)$ is *globally strictly convex* on $(0, \infty)$. Since $\psi(\alpha) - \log\alpha = -\frac{1}{2\alpha} - \int _ {0}^{\infty}\frac{t - \lfloor t \rfloor - 1/2}{(\alpha + t)^{2}}\thinspace dt$ increases strictly from $-\infty$ (as ${\alpha \downarrow 0}$) to ${0}$ (as $\alpha \to \infty$), a finite MLE $(\widehat{\alpha}, \widehat{\beta}) \in (0, \infty)^{2}$ exists (and is unique) *if and only if* the $X _ {i}$ are not all identical ($\Delta _ {n} \gt 0$); if $X _ {1} = \dots = X _ {n} \gt 0$ ($\Delta _ {n} = 0$, e.g., $n = 1$), $(f^{\ast})^{\prime}(\alpha) \lt 0$ for all ${\alpha \gt 0}$ and $\inf _ {\alpha \gt 0}f^{\ast}(\alpha)$ is unattained as $\alpha \to \infty$.

**Note.** The sample mean is denoted by X̄ₙ. Section 3.17 introduces the gamma distribution. Section 12.8 Nested Minimization. Source passage: Ch_12/Ch_12.md, lines 734-758; manuscript p. 268.

---

### Example (12.9 scaled t reparameterization)

**Depends on:** Example (12.6 scaled t likelihood grid)

**Statement.**
Coefficient orthogonality can speed convergence and improve performance. A lack of orthogonality induces ridges into the criterion surface which can be very difficult for the optimization to solve. Iterations need to navigate down a ridge, which can be painfully slow when curved. In a regression setting we know that highly correlated regressors can often be rendered roughly orthogonal by taking differences.

In nonlinear models it can be more difficult to achieve orthogonality, but the rough guide is to aim to have coefficients which control different aspects of the problem. In the scaled student t example used in this section, part of the problem is that both the scale $s^{2}$ and degree of freedom parameter $r$ affect the variance of the observations. An alternative parameterization is to write the model as a function of the variance $\sigma^{2}$ and degree of freedom parameter. This likelihood appears to be a more complicated function of the parameters but they are also more orthogonal. Reparameterization in this case leads to a likelihood which is simpler to optimize.

**Note (addendum).** Mathematical completion: Reparameterizing from $(s^{2}, r)$ to variance $\sigma^{2} = \frac{r}{r - 2}s^{2}$ (`Result (3.14 scaled Student t variance)`) and $r$ defines a $C^{\infty}$ diffeomorphism $(s^{2}, r) \mapsto (\sigma^{2}, r)$ of $(0, \infty) \times (2, \infty)$ onto itself (requiring $r \gt 2$ so $\sigma^{2} \lt \infty$ and $s^{2} = \frac{r - 2}{r}\sigma^{2} \gt 0$). Analytically, per-observation Fisher information for the scaled Student $t$ satisfies $I _ {s^{2}, s^{2}} = \frac{r}{2s^{4}(r + 3)}$, $I _ {s^{2}, r} = -\frac{1}{s^{2}(r + 1)(r + 3)}$, and $I _ {rr} = \frac{1}{4}(\psi _ {1}(\frac{r}{2}) - \psi _ {1}(\frac{r+1}{2})) - \frac{r + 5}{2r(r + 1)(r + 3)} = \frac{7}{2r^{4}} + O(r^{-5})$ as $r \to \infty$ (Lange et al. (1989)), so the normalized off-diagonal Fisher entry $\frac{I _ {s^{2}, r}}{\sqrt{I _ {s^{2}, s^{2}}I _ {rr}}}$ approaches $-\frac{2}{\sqrt{7}} \approx -0.7559$ and the asymptotic correlation of $(\widehat{s}^{2}, \widehat{r})$ from $𝑰^{-1}$ approaches $+\frac{2}{\sqrt{7}} \approx +0.7559$ as $r \to \infty$ (explaining the strong positive ridge in Figure 12.4(a)). Under $s^{2} = \frac{r - 2}{r}\sigma^{2}$ ($\frac{\partial s^{2}}{\partial\sigma^{2}} = \frac{r - 2}{r}$, $\frac{\partial s^{2}}{\partial r} = \frac{2\sigma^{2}}{r^{2}}$), the Hessian/information transformation rule (Magnus and Neudecker (2019, Theorem 6.9)) cancels the leading $O(r^{-2})$ cross-term: $J _ {\sigma^{2}, \sigma^{2}} = \frac{r}{2\sigma^{4}(r + 3)}$, $J _ {\sigma^{2}, r} = \frac{3}{\sigma^{2}(r - 2)(r + 1)(r + 3)} = O(r^{-3})$, and $J _ {rr} = \frac{3}{2r^{4}} + O(r^{-5})$, so the asymptotic correlation between $\widehat{\sigma}^{2}$ and $\widehat{r}$ decays at rate $-\frac{2\sqrt{3}}{r} + O(r^{-2}) \to 0$ as $r \to \infty$ (achieving asymptotic parameter orthogonality in the sense of Cox and Reid (1987) for moderate and large $r$, though coupling diverges as $r \downarrow 2$).

**Note.** Section 12.9 Tips and Tricks. Source passage: Ch_12/Ch_12.md, lines 770-772; manuscript p. 268-269.

**Note (references).** (1) Cox, David R. and Nancy Reid (1987): “Parameter orthogonality and approximate conditional inference,” *Journal of the Royal Statistical Society: Series B*, 49, 1-18. · [DOI 10.1111/j.2517-6161.1987.tb01422.x](https://doi.org/10.1111/j.2517-6161.1987.tb01422.x) (2) Lange, Kenneth L., Roderick J. A. Little, and Jeremy M. G. Taylor (1989): “Robust statistical modeling using the t distribution,” *Journal of the American Statistical Association*, 84, 881-896. · [DOI 10.1080/01621459.1989.10478852](https://doi.org/10.1080/01621459.1989.10478852) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Example (12.9 log variance and logit)

**Depends on:** none

**Statement.**
A possible alternative to constrained minimization is reparameterization. For example, if $\sigma^{2}\gt0$ we can reparameterize as $\theta=\log \sigma^{2}$. If $p \in[0,1]$ we can reparameterize as $\theta=\log (p /(1-p))$. This is generally not recommended. The reason is that the transformed criterion may be highly non-convex and more difficult to optimize. It is generally better to use as convex a criterion as possible and impose constraints using the interior point algorithm using standard constrained optimization software.

**Note (printed slip).** The passage writes p ∈ [0, 1] before applying the logit reparameterization θ = log(p/(1 − p)), which is defined and finite only on the open interval 0 < p < 1.

**Note (addendum).** Mathematical completion: Under a $C^{2}$ diffeomorphism $x = \psi(\theta)$ from $ℝ$ onto an open constraint interval (here $\sigma^{2} = e^{\theta} \in (0, \infty)$ or $p = (1 + e^{-\theta})^{-1} \in (0, 1){}$), $\tilde{f}(\theta) := f(\psi(\theta))$ preserves interior global and local minimizers, whereas boundary minimizers (such as $p = 0$ or $p = 1$ in Binomial likelihoods with ${0}$ or $n$ successes) are sent to $\theta = \pm\infty$ where $\inf _ {\theta \in ℝ}\tilde{f}(\theta)$ is unattained. For second-order geometry, the Hessian chain rule $(\tilde{f})^{\prime\prime}(\theta) = f^{\prime\prime}(\psi(\theta))(\psi^{\prime}(\theta))^{2} + f^{\prime}(\psi(\theta))\psi^{\prime\prime}(\theta)$ (Magnus and Neudecker (2019, Theorem 6.8)) preserves strict positive curvature at stationary points ($f^{\prime}(\psi(\theta _ {0})) = 0$), but away from $\theta _ {0}$ the nonlinear curvature term $f^{\prime}(\psi(\theta))\psi^{\prime\prime}(\theta)$ can destroy convexity and flatten gradients in the tails — for instance, convex $f(\sigma^{2}) = (\sigma^{2} - 1)^{2}$ becomes $\tilde{f}(\theta) = (e^{\theta} - 1)^{2}$, which is strictly concave for all $\theta \lt -\log 2$ (note, however, that for a Binomial negative log-likelihood $-k\log p - (n - k)\log(1 - p)$ with $0 \lt k \lt n$, the canonical exponential-family logit parameter $\theta = \log(p/(1 - p))$ actually yields the globally strictly convex criterion $-k\theta + n\log(1 + e^{\theta}){}$).

**Note.** Section 12.9 Tips and Tricks. Source passage: Ch_12/Ch_12.md, lines 774-774; manuscript p. 269.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
