[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.7 optimal bandwidth and convergence rates)

**Depends on:** Definition (17.7 asymptotic integrated mean squared error), Theorem 17.3, Exercise 17.2

**Regime.** i.i.d. kernel density estimation at the AIMSE-optimal bandwidth, under the IMSE expansion in Theorem 17.3. inherited: Theorem 17.3.

**Delivers.** Bandwidth order $n^{-1/5}$, AIMSE order $n^{-4/5}$ and root-error rate $n^{-2/5}$.

**Statement.**
This bandwidth takes the form $h _ {0}=c n^{-1 / 5}$ so satisfies the intruiging rate $h _ {0} \sim n^{-1 / 5}$.

A common error is to interpret $h _ {0} \sim n^{-1 / 5}$ as meaning that a user can set $h=n^{-1 / 5}$. This is incorrect and can be a huge mistake in an application. The constant $c$ is critically important as well.

When $h \sim n^{-1 / 5}$ then AIMSE $\sim n^{-4 / 5}$ which means that the density estimator converges at the rate $n^{-2 / 5}$. This is slower than the standard $n^{-1 / 2}$ parametric rate. This is a common finding in nonparametric analysis. An interpretation is that nonparametric estimation problems are harder than parametric problems, so more observations are required to obtain accurate estimates.

**Referenced equations:**

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

**Proof.**
The AIMSE (17.10) shows that $\widehat{f}(x)$ is less accurate when $R\left(f^{\prime \prime}\right)$ is large, meaning that accuracy deteriorates with increased curvature in $f(x)$. The expression also shows that the first term (the squared bias) of the AIMSE is increasing in $h$, but the second term (the variance) is decreasing in $h$. Thus the choice of $h$ affects (17.10) with a trade-off between bias and variance.

We can calculate the bandwidth $h$ which minimizes the AIMSE by solving the first-order condition. (See Exercise 17.2.) The solution is

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Note (addendum).** Mathematical completion: Here $a _ n \sim b _ n$ denotes exact asymptotic order $a _ n \asymp b _ n$ ($a _ n / b _ n \to c \in (0, \infty)$ rather than $a _ n / b _ n \to 1$). Assuming $0 \lt R(f'') \lt \infty$ and $0 \lt R _ K \lt \infty$, any bandwidth $h _ n = c n^{-1/5}$ ($c \gt 0$) satisfies $h _ n \to 0$ and $n h _ n = c n^{4/5} \to \infty$, yielding $\mathop{\mathrm{IMSE}}\nolimits(h _ n) = \left(\frac{1}{4}R(f'')c^4 + R _ K c^{-1}\right)n^{-4/5} + o(n^{-4/5})$ by `Theorem 17.3`; Markov's inequality (`Theorem 7.3`) applied to $\Vert\widehat{f} - f\Vert _ {L^2(ℝ)}^2$ then gives the $\text{root-}L^2$ convergence rate $\Vert\widehat{f} - f\Vert _ {L^2(ℝ)} = O _ p(n^{-2/5})$ (pointwise, $\vert\widehat{f}(x) - f(x)\vert = O _ p(n^{-2/5})$ needs in addition the local hypotheses of `Theorem 17.1` and `Theorem 17.2`, e.g. $f''$ continuous near $x$; under $f \in H^2(ℝ)$ alone it can fail: for $f(y) \propto (1 + \vert y\vert^{5/3})\phi(y)$ the bias at $x = 0$ has exact order $h^{5/3}$, so $n^{2/5}\vert\widehat{f}(0) - f(0)\vert \to \infty$ in probability when $h = c n^{-1/5}$). In minimax theory, $n^{-2/5}$ is unimprovable over $C^2$/Hölder/Sobolev smoothness $\beta = 2$ across *all* measurable estimators: more generally, for univariate smoothness ${\beta \gt 0}$ (Tsybakov (2009, Definition 1.2) and Tsybakov (2009, Definition 1.5)), $\text{order-}\lfloor\beta\rfloor$ kernels with $h _ n \asymp n^{-1/(2\beta+1)}$ achieve $\sup _ {f}𝔼 _ f[\Vert\widehat{f} - f\Vert _ {L^2}^2] = O(n^{-2\beta/(2\beta+1)})$ by Tsybakov (2009, Theorem 1.1), Tsybakov (2009, Theorem 1.2), and Tsybakov (2009, Theorem 1.3), matching the minimax lower bound $\liminf _ {n\to\infty}\inf _ {\widetilde{f} _ n}\sup _ f n^{2\beta/(2\beta+1)}𝔼 _ f[\Vert\widetilde{f} _ n - f\Vert _ {L^2}^2] \gt 0$ of Ibragimov and Has'minskii (1981) and Stone (1980) (cf. regression counterparts Tsybakov (2009, Theorem 2.8) and Tsybakov (2009, Theorem 2.9)). Finally, for multivariate kernel density estimation of $f : ℝ^d \to [0, \infty)$ ($d \ge 1$) with scalar bandwidth $h \gt 0$ and product second-order kernel $𝑲(u) = \prod _ {j=1}^d K(u _ j)$, the $d$-dimensional Jacobian $du = h^{-d}\thinspace dv$ keeps squared bias $O(h^4)$ while scaling variance as $O((n h^d)^{-1})$ (requiring $h \to 0$ and $n h^d \to \infty$), so minimizing $c _ 1 h^4 + c _ 2 (n h^d)^{-1}$ yields $h _ 0 \asymp n^{-1/(4+d)}$, $\mathop{\mathrm{IMSE}}\nolimits \asymp n^{-4/(4+d)}$, and $\text{root-}L^2$ rate $O _ p(n^{-2/(4+d)})$ (Li and Racine (2007, Theorem 1.3) and Li and Racine (2007, Theorem 1.5); compare `hansen_2022_econometrics :: Theorem 19.11` and `hansen_2022_econometrics :: Definition (19.23 curse of dimensionality)`).

**Note.** The preceding text identifies the bias–variance trade-off and obtains the bandwidth by first-order minimization. It refers the minimization calculation to Exercise 17.2. The book poses the minimization as Exercise 17.2, which is UNVERIFIED. Section 17.7 IMSE of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 284-288; proof lines 276-282; manuscript p. 344.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Ibragimov, Ildar A. and Rafail Z. Has'minskii (1981): *Statistical Estimation: Asymptotic Theory*, Springer. · [DOI 10.1007/978-1-4899-0027-2](https://doi.org/10.1007/978-1-4899-0027-2) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Stone, Charles J. (1980): “Optimal rates of convergence for nonparametric estimators,” *The Annals of Statistics*, 8, 1348-1360. · [DOI 10.1214/aos/1176345206](https://doi.org/10.1214/aos/1176345206) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/IMSEAndEpanechnikov.lean#L228-L392). Also: [`result_17_7_optimal_bandwidth_convergence_of_H2`](../../../lean/Hansen_PSE/Ch17/IMSEAndEpanechnikov.lean#L831-L856)
