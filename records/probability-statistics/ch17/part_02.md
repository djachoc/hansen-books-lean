[Probability and Statistics: records](../README.md) / [`ch17`](../ch17.md) / part 2 of 3

### Definition (17.7 integrated mean squared error)

**Depends on:** Definition (17.3 kernel density estimator)

**Statement.**
A useful measure of precision of a density estimator is its **integrated mean squared error** (IMSE).

$$
    \mathop{\mathrm{IMSE}}\nolimits=\int _ {-\infty}^{\infty} 𝔼\left[(\widehat{f}(x)-f(x))^{2}\right] d x.
$$

It is the average precision of $\widehat{f}(x)$ over all values of $x$.

**Note (addendum).** Mathematical completion: Because $(x, \omega) \mapsto (\widehat{f}(x)(\omega) - f(x))^2 \ge 0$ is jointly $ℬ(ℝ) \otimes ℱ$-measurable, Tonelli's theorem (Bass (2024, Theorem 11.3)) implies that $\mathop{\mathrm{IMSE}}\nolimits$ is well-defined in $[0, \infty]$ and equals the mean integrated squared error $𝔼\negthinspace\left[\int _ {-\infty}^\infty (\widehat{f}(x) - f(x))^2\thinspace dx\right] = 𝔼[\Vert\widehat{f} - f\Vert _ {L^2(ℝ)}^2]$ (cf. `hansen_2022_econometrics :: Definition (19.12 integrated mean-squared error)`). Under `Definition 17.1` and $h \gt 0$, every sample satisfies $\int _ {-\infty}^\infty \widehat{f}(x)^2\thinspace dx \le \frac{\bar{K}}{h}\int _ {-\infty}^\infty \widehat{f}(x)\thinspace dx = \frac{\bar{K}}{h} \lt \infty$, so $\mathop{\mathrm{IMSE}}\nolimits \lt \infty$ holds if and only if $f \in L^2(ℝ)$ ($R(f) := \int _ {-\infty}^\infty f(x)^2\thinspace dx \lt \infty$): for example, the valid $\mathop{\mathrm{Beta}}\nolimits(1/2, 1)$ density $f(x) = \frac{1}{2}x^{-1/2}\mathbb{1} _ {(0, 1)}(x)$ satisfies $\int _ 0^1 f(x)^2\thinspace dx = \infty$, yielding $\Vert\widehat{f} - f\Vert _ {L^2(ℝ)}^2 = \infty$ on every sample and $\mathop{\mathrm{IMSE}}\nolimits = \infty$. When $f \in L^2(ℝ)$, integrating $𝔼[(\widehat{f}(x) - f(x))^2] = (\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)])^2 + \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]$ yields $\mathop{\mathrm{IMSE}}\nolimits(h) = \int _ {-\infty}^\infty (𝔼[\widehat{f}(x)] - f(x))^2\thinspace dx + \int _ {-\infty}^\infty \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]\thinspace dx$, which by Plancherel's theorem (Tsybakov (2009, Theorem 1.4) via Tsybakov (2009, Lemma 1.2)) also admits the exact finite-sample Fourier representation $\mathop{\mathrm{IMSE}}\nolimits(h) = \frac{1}{2\pi}\int _ {-\infty}^\infty \bigl(\vert1 - \widehat{K}(h\omega)\vert^2\vert\varphi _ X(\omega)\vert^2 + \frac{1}{n}(1 - \vert\varphi _ X(\omega)\vert^2)\vert\widehat{K}(h\omega)\vert^2\bigr)\thinspace d\omega$ with $\varphi _ X(\omega) = 𝔼[e^{i\omega X}]$ and $\widehat{K}(t) = \int _ {-\infty}^\infty e^{itu}K(u)\thinspace du$. Moreover, expanding $\Vert\widehat{f} _ h - f\Vert _ {L^2}^2 = \int _ {-\infty}^\infty \widehat{f} _ h(x)^2\thinspace dx - 2\int _ {-\infty}^\infty \widehat{f} _ h(x)f(x)\thinspace dx + R(f)$ motivates Rudemo (1982) and Bowman (1984) leave-one-out least-squares cross-validation $\mathop{\mathrm{CV}}\nolimits(h) := \int _ {-\infty}^\infty \widehat{f} _ h(x)^2\thinspace dx - \frac{2}{n}\sum _ {i=1}^n \widehat{f} _ {h,-i}(X _ i)$ with $\widehat{f} _ {h,-i}(x) := \frac{1}{(n-1)h}\sum _ {j \ne i} K((X _ j - x)/h)$, which satisfies the exact finite-sample unbiasedness $𝔼[\mathop{\mathrm{CV}}\nolimits(h)] = \mathop{\mathrm{IMSE}}\nolimits(h) - R(f)$ for all $h \gt 0$ (Tsybakov (2009, Proposition 1.9)) and is asymptotically $\mathop{\mathrm{IMSE}}\nolimits$-optimal by Stone (1984) (compare regression cross-validation in Härdle and Marron (1985, Theorem 1), Härdle, Hall, and Marron (1988, Theorem 1), `hansen_2022_econometrics :: Definition (19.12 cross-validation criterion)`, and `hansen_2022_econometrics :: Theorem 19.7`).

**Note.** Section 17.7 IMSE of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 248-254; manuscript p. 343-344.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Bowman, Adrian W. (1984): “An alternative method of cross-validation for the smoothing of density estimates,” *Biometrika*, 71, 353-360. · [DOI 10.1093/biomet/71.2.353](https://doi.org/10.1093/biomet/71.2.353) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Härdle, W. and J. S. Marron (1985), "Optimal bandwidth selection in nonparametric regression function estimation," The Annals of Statistics, 13(4), 1465-1481. · [DOI 10.1214/aos/1176349748](https://doi.org/10.1214/aos/1176349748) (5) Härdle, W., P. Hall and J. S. Marron (1988), "How far are automatically chosen regression smoothing parameters from their optimum?" Journal of the American Statistical Association, 83(401), 86-95. · [DOI 10.1080/01621459.1988.10478568](https://doi.org/10.1080/01621459.1988.10478568) (6) Rudemo, Mats (1982): “Empirical choice of histograms and kernel density estimators,” *Scandinavian Journal of Statistics*, 9, 65-78. · No DOI, ISBN or JSTOR identifier found. (7) Stone, Charles J. (1984): “An asymptotically optimal window selection rule for kernel density estimates,” *The Annals of Statistics*, 12, 1285-1297. · [DOI 10.1214/aos/1176346792](https://doi.org/10.1214/aos/1176346792) (8) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Definition (17.7 roughness of the second derivative)

**Depends on:** none

**Statement.**
where

$$
    R\left(f^{\prime \prime}\right)=\int _ {-\infty}^{\infty}\left(f^{\prime \prime}(x)\right)^{2} d x
$$

is called the **roughness** of the second derivative $f^{\prime \prime}(x)$.

**Note (addendum).** Mathematical completion: Well-posedness requires $f$ to belong to the second-order Sobolev space $H^2(ℝ) = W^{2,2}(ℝ)$ (Tsybakov (2009, Definition 1.5)), meaning $f$ is differentiable on $ℝ$ with locally absolutely continuous first derivative $f'$ and weak (or classical) second derivative $f'' \in L^2(ℝ)$ so that $R(f'') \in [0, \infty)$. Notice two automatic analytical consequences for any probability density $f \in L^1(ℝ) \cap H^2(ℝ)$: first, strict positivity $R(f'') \gt 0$ holds because $R(f'') = 0$ implies $f'' = 0$ Lebesgue-a.e., forcing $f(x) = a + b x$ everywhere on $ℝ$ by `Theorem A.20`, which contradicts $f \ge 0$ and $\int _ {-\infty}^\infty f(x)\thinspace dx = 1$ (whereas if $f$ has jump discontinuities or kinks, as in `Exercise 17.3`, the pointwise integral of $(f'')^2$ off the singular set misses distributional Dirac/jump parts and fails to govern IMSE); second, $f \in L^1(ℝ)$ and $R(f'') \lt \infty$ automatically imply both $\Vert f\Vert _ \infty \lt \infty$ and $R(f) = \int _ {-\infty}^\infty f(x)^2\thinspace dx \lt \infty$, since via tempered-distribution differentiation and $L^2$ Plancherel (Tsybakov (2009, Section 1.3)) the Fourier transform satisfies $\vert\widehat{f}(\omega)\vert \le \Vert f\Vert _ {L^1} = 1$ on $[-1, 1]$ and $\vert\widehat{f}(\omega)\vert = \omega^{-2}\vert\widehat{f''}(\omega)\vert$ for ${\vert\omega\vert \gt 1}$, giving $\Vert\widehat{f}\Vert _ {L^1} \le 2 + \bigl(\int _ {\vert\omega\vert\gt1}\omega^{-4}\thinspace d\omega\bigr)^{1/2}(2\pi R(f''))^{1/2} \lt \infty$ and $2\pi R(f) = \Vert\widehat{f}\Vert _ {L^2}^2 \le 2 + 2\pi R(f'') \lt \infty$.

**Note.** Section 17.7 IMSE of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 261-267; manuscript p. 344.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Definition (17.7 asymptotic integrated mean squared error)

**Depends on:** Definition (17.7 roughness of the second derivative), Definition (17.7 integrated mean squared error)

**Statement.**
The leading term

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

is called the **asymptotic integrated mean squared error**. The AIMSE is an asymptotic approximation to the IMSE. In nonparametric theory is it common to use AIMSE to assess precision.

**Note (addendum).** Mathematical completion: Formula (17.10) assumes $n \ge 1$, $h \gt 0$, $0 \lt R _ K \lt \infty$, $0 \lt R(f'') \lt \infty$, and a normalized second-order kernel satisfying `Definition 17.1` and `Definition 17.2` ($\mu _ 2(K) = \int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$; cf. `hansen_2022_econometrics :: Definition (19.8 AMSE and AIMSE)`); for an unnormalized second-order kernel satisfying `Definition 17.1`, the leading integrated squared-bias term carries a factor $\mu _ 2(K)^2$, giving $\mathop{\mathrm{AIMSE}}\nolimits(h) = \frac{1}{4}\mu _ 2(K)^2 R(f'') h^4 + \frac{R _ K}{nh}$. Remarkably, by Tsybakov (2009, Proposition 1.4) and the argument of Tsybakov (2009, Proposition 1.5) and Tsybakov (2009, Theorem 1.3) at $\beta = 2$ (keeping the factor $\int _ 0^1 \tau\thinspace d\tau = \frac{1}{2}$ that Tsybakov's last step bounds by ${1}$, which sharpens his printed bias constant $R(f'')h^4$ to $\frac{1}{4}R(f'')h^4$), whenever $K$ satisfies `Definition 17.1` and `Definition 17.2` ($K \ge 0$, $\mu _ 2(K) = 1$) and $f \in H^2(ℝ)$, $\mathop{\mathrm{AIMSE}}\nolimits(h)$ is not merely an asymptotic approximation—it is an exact *non-asymptotic global upper bound* $\mathop{\mathrm{IMSE}}\nolimits(h) \le \frac{1}{4}R(f'')h^4 + \frac{R _ K}{nh}$ valid for every $n \ge 1$ and every $h \gt 0$.

**Note.** The kernel roughness is defined in (17.8). The first term is integrated squared bias and the second is integrated variance. Section 17.7 IMSE of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 268-274; manuscript p. 344.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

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

---

### Theorem 17.3

**Depends on:** Theorem 17.1, Theorem 17.2, Definition (17.7 integrated mean squared error), Definition (17.7 roughness of the second derivative), Definition (17.7 asymptotic integrated mean squared error), Exercise 17.2

**Regime.** i.i.d. observations with uniformly continuous second derivative of f and a normalized kernel, under the bias and variance expansions of Theorems 17.1 and 17.2. inherited: Theorem 17.1, Theorem 17.2.

**Delivers.** Asymptotic IMSE expansion and its AIMSE-minimizing bandwidth.

**Statement.**
**Theorem 17.3** If $f^{\prime \prime}(x)$ is uniformly continuous, then

$$
    \text { IMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h}+o\left(h^{4}\right)+o\left((n h)^{-1}\right) .
$$

The leading terms (the AIMSE) are minimized by the bandwidth $h _ {0}$ in (17.11).

**Proof.**
Using Theorems 17.1 and 17.2 we can calculate that it equals

$$
    \text { IMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h}+o\left(h^{4}\right)+o\left(\frac{1}{n h}\right)
$$

We can calculate the bandwidth $h$ which minimizes the AIMSE by solving the first-order condition. (See Exercise 17.2.) The solution is

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Note (addendum).** Mathematical completion: Both the statement and the sketched text derivation omit essential hypotheses and $L^2$ steps (cf. Tsybakov (2009, Proposition 1.6), Tsybakov (2009, Proposition A.1), and companion `hansen_2022_econometrics :: Theorem 19.3`): (1) *Exact hypotheses*: Assume $h \to 0$ (and $nh \to \infty$ so $\mathop{\mathrm{IMSE}}\nolimits(h) \to 0$), i.i.d. observations with density $f \in H^2(ℝ)$ (Tsybakov (2009, Definition 1.5), i.e., $f \in C^1(ℝ)$ with locally absolutely continuous $f'$ and $0 \lt R(f'') = \int _ {-\infty}^\infty (f''(x))^2\thinspace dx \lt \infty$, which automatically implies $\Vert f\Vert _ \infty \lt \infty$ and $R(f) = \int _ {-\infty}^\infty f(x)^2\thinspace dx \lt \infty$ by `Definition (17.7 roughness of the second derivative)`), and a normalized second-order kernel $K$ satisfying `Definition 17.1` and `Definition 17.2` (bounded kernel support is not required). Uniform continuity of $f''$ on $ℝ$ alone does *not* imply $R(f'') \lt \infty$: choosing a nonnegative bump $\psi \in C _ c^\infty((0, 1))$ with $\int _ 0^1 \psi(t)\thinspace dt = 1$ and setting $f(x) = c\sum _ {k=1}^\infty k^{-2}\psi(x - k)(1 - \cos(2\pi \lfloor k^{3/4}\rfloor (x - k)))$, with $c \gt 0$ chosen so that $\int _ {-\infty}^\infty f(x)\thinspace dx = 1$ (the series has finite positive total mass), produces a $C^\infty$ density with $f''(x) = O(k^{-1/2}) \to 0$ as $\vert x\vert \to \infty$ (hence $f''$ is uniformly continuous on $ℝ$), yet $\int _ k^{k+1}(f''(x))^2\thinspace dx \asymp k^{-1}$ so $R(f'') = \infty$; conversely, $f \in H^2(ℝ)$ suffices without requiring uniform continuity of $f''$. (2) *Complete* $L^2$ *proof of the IMSE expansion* (pointwise $o(h^2)$ and $o((n h)^{-1})$ from `Theorem 17.1` and `Theorem 17.2` cannot be integrated over $(-\infty, \infty)$ without uniform $L^2$ control): For the integrated variance, (17.6) and Tonelli's theorem for the nonnegative integrand $h^{-2}K((v - x)/h)^2 f(v)$ (whose finite iterated integral $R _ K/h$ then also licenses Fubini, `Theorem A.23`) give $\int _ {-\infty}^\infty \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]\thinspace dx = \frac{1}{nh}\int _ {-\infty}^\infty f(v)\negthinspace\left(\int _ {-\infty}^\infty \frac{1}{h}K\negthinspace\left(\frac{v - x}{h}\right)^2 dx\right)\negthinspace dv - \frac{1}{n}\int _ {-\infty}^\infty (𝔼[\widehat{f}(x)])^2\thinspace dx = \frac{R _ K}{nh} - \frac{1}{n}\Vert 𝔼[\widehat{f}]\Vert _ {L^2}^2$ identically (Tsybakov (2009, Proposition 1.4)); by Young's convolution inequality (Bass (2024, Proposition 15.7) and Bass (2024, Theorem 24.2)), $0 \le \Vert 𝔼[\widehat{f}]\Vert _ {L^2}^2 \le \Vert K\Vert _ {L^1}^2 \Vert f\Vert _ {L^2}^2 = R(f) \lt \infty$, so $\frac{1}{n}\Vert 𝔼[\widehat{f}]\Vert _ {L^2}^2 = O(n^{-1}) = o((nh)^{-1})$ as $h \to 0$. For the integrated squared bias, integration by parts (`Theorem A.21`) gives the integral Taylor remainder $f(x + hu) - f(x) - f'(x)hu = h^2 u^2 \int _ 0^1 (1 - t)f''(x + thu)\thinspace dt$ for a.e. $x$; substituting into (17.3) with $\int _ {-\infty}^\infty u K(u)\thinspace du = 0$ and $\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$ yields $\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)] - \frac{1}{2}h^2 f''(x) = h^2 \int _ {-\infty}^\infty u^2 K(u)\int _ 0^1 (1 - t)(f''(x + thu) - f''(x))\thinspace dt\thinspace du$. Applying the generalized Minkowski integral inequality in $L^2(ℝ)$ (Tsybakov (2009, Lemma 1.1) and Tsybakov (2009, Lemma A.1)) gives $\Vert\mathop{\mathrm{bias}}\nolimits[\widehat{f}] - \frac{1}{2}h^2 f''\Vert _ {L^2} \le h^2 \int _ {-\infty}^\infty u^2 K(u)\int _ 0^1 (1 - t)\Vert f''(\cdot + thu) - f''(\cdot)\Vert _ {L^2}\thinspace dt\thinspace du = o(h^2)$ as $h \to 0$ by `Theorem A.26` (Bass (2024, Theorem 7.9)), since $\Vert f''(\cdot + s) - f''(\cdot)\Vert _ {L^2} \to 0$ as $s \to 0$ (Tsybakov (2009, Lemma A.2)) and $\Vert f''(\cdot + thu) - f''(\cdot)\Vert _ {L^2} \le 2 R(f'')^{1/2}$; squaring via Cauchy–Schwarz (Bass (2024, Proposition 15.1)) yields $\int _ {-\infty}^\infty (\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)])^2\thinspace dx = \frac{1}{4}R(f'')h^4 + o(h^4)$. (3) *Unique global minimization of AIMSE*: Since $R _ K \gt 0$ and $R(f'') \gt 0$, $A(h) := \frac{1}{4}R(f'')h^4 + \frac{R _ K}{nh}$ on $(0, \infty)$ satisfies $A'(h) = R(f'')h^3 - \frac{R _ K}{nh^2} = 0 \iff h = h _ 0$ in (17.11) and $A''(h) = 3 R(f'')h^2 + \frac{2 R _ K}{nh^3} \gt 0$ for all $h \gt 0$, so strict convexity implies $h _ 0$ is the unique global minimizer on $(0, \infty)$.

**Note.** The preceding text invokes the pointwise bias and variance and gives the first-order minimizer. The book defers the minimization calculation to Exercise 17.2, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.7 IMSE of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 292-298; proof lines 255-259, 278-282; manuscript p. 344.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/IMSEAndEpanechnikov.lean#L163-L226). Also: [`theorem_17_3_memLp_two`](../../../lean/Hansen_PSE/Ch17/IMSEAndEpanechnikov.lean#L674-L802), [`theorem_17_3_of_H2`](../../../lean/Hansen_PSE/Ch17/IMSEAndEpanechnikov.lean#L804-L829)

---

### Theorem 17.4

**Depends on:** Definition (17.7 asymptotic integrated mean squared error), Definition 17.2, Definition (17.3 common normalized kernels)

**Regime.** Deterministic AIMSE comparison among nonnegative normalized second-order kernels. inherited: Definition 17.1, Definition 17.2.

**Delivers.** AIMSE optimality of the Epanechnikov kernel.

**Statement.**
**Theorem 17.4** AIMSE is minimized by the Epanechnikov kernel.

**Referenced equations:**

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

**Proof.**
Expression (17.10) shows that the choice of kernel function affects the AIMSE only through $R _ {K}$. This means that the kernel with the smallest $R _ {K}$ will have the smallest AIMSE. As shown by Hodges and Lehmann (1956), $R _ {K}$ is minimized by the Epanechnikov kernel. This means that density estimation with the Epanechnikov kernel is AIMSE efficient. This observation led Epanechnikov (1969) to recommend this kernel for density estimation.

We now show Theorem 17.4. To do so we use the calculus of variations. Construct the Lagrangian

$$
    ℒ\left(K, \lambda _ {1}, \lambda _ {2}\right)=\int _ {-\infty}^{\infty} K(u)^{2} d u-\lambda _ {1}\left(\int _ {-\infty}^{\infty} K(u) d u-1\right)-\lambda _ {2}\left(\int _ {-\infty}^{\infty} u^{2} K(u) d u-1\right).
$$

The first term is $R _ {K}$. The constraints are that the kernel integrates to one and the second moment is 1. Taking the derivative with respect to $K(u)$ and setting to zero we obtain

$$
    \frac{d}{d K(u)} ℒ\left(K, \lambda _ {1}, \lambda _ {2}\right)=\left(2 K(u)-\lambda _ {1}-\lambda _ {2} u^{2}\right) \mathbb{1}\lbrace K(u) \geq 0\rbrace=0 .
$$

Solving for $K(u)$ we find the solution

$$
    K(u)=\frac{1}{2}\left(\lambda _ {1}+\lambda _ {2} u^{2}\right) \mathbb{1}\left\lbrace\lambda _ {1}+\lambda _ {2} u^{2} \geq 0\right\rbrace
$$

which is a truncated quadratic.

The constants $\lambda _ {1}$ and $\lambda _ {2}$ may be found by seting $\int _ {-\infty}^{\infty} K(u) d u=1$ and $\int _ {-\infty}^{\infty} u^{2} K(u) d u=1$. After some algebra we find the solution is the Epanechnikov kernel as listed in Table 17.1.

**Note (addendum).** The displayed first-order equation uses the indicator of K(u) ≥ 0, which is one even where the kernel vanishes. Stationarity on the positive support and the inequality at zero are distinct conditions for this constrained minimum.

**Note (addendum).** Mathematical completion (valid proof of Epanechnikov optimality): Under `Definition 17.1` and `Definition 17.2` ($\mu _ 2(K) = 1$), $\mathop{\mathrm{AIMSE}}\nolimits(h)$ in (17.10) at any fixed $h \gt 0$ (and $\mathop{\mathrm{AIMSE}}\nolimits _ 0(K) = \frac{5}{4}R(f'')^{1/5}R _ K^{4/5}n^{-4/5}$ at each kernel's optimal bandwidth when $0 \lt R(f'') \lt \infty$) is strictly increasing in $R _ K = \int _ {-\infty}^\infty K(u)^2\thinspace du$ (cf. `hansen_2022_econometrics :: Theorem 19.4`). Note two crucial scope qualifications: first, the nonnegativity constraint $K(u) \ge 0$ (item 1 of `Definition 17.1`) is indispensable—without $K \ge 0$, signed kernels on $[-L, L]$ with $\int _ {-L}^L K(u)\thinspace du = 1$ and $\int _ {-L}^L u^2 K(u)\thinspace du = 1$ achieve $R _ K = O(L^{-1}) \to 0$ as $L \to \infty$, and higher-order/sinc kernels achieve $o(n^{-4/5})$ risk on smoother densities (Tsybakov (2009, Proposition 1.7)); second, Epanechnikov minimizes leading *asymptotic* $\mathop{\mathrm{AIMSE}}\nolimits$ over nonnegative second-order kernels, whereas in *exact* finite-sample $\mathop{\mathrm{IMSE}}\nolimits$ over general symmetric $L^1 \cap L^2$ kernels its Fourier transform oscillates below ${0}$ so it is inadmissible in the sense of Tsybakov (2009, Definition 1.6) by Tsybakov (2009, Proposition 1.8) and Tsybakov (2009, Corollary 1.1) (Cline (1988)). To supply a complete, non-heuristic proof of $R _ K \ge R _ {K _ \ast}$ over all measurable $K : ℝ \to [0, \infty)$ with $\int _ {-\infty}^\infty K(u)\thinspace du = 1$ and $\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$ (and solve explicitly for the omitted multipliers $\lambda _ 1 = \frac{3}{2\sqrt{5}}$ and $\lambda _ 2 = -\frac{3}{10\sqrt{5}}$), let $q(u) := \frac{1}{2}(\lambda _ 1 + \lambda _ 2 u^2) = \frac{3}{4\sqrt{5}}\negthinspace\left(1 - \frac{u^2}{5}\right)$ on $ℝ$ and let $K _ \ast(u) := \max(q(u), 0) = q(u)\mathbb{1}\lbrace\vert u\vert \lt \sqrt{5}\rbrace$ be the normalized Epanechnikov kernel, which satisfies $\int _ {-\infty}^\infty K _ \ast(u)\thinspace du = 1$, $\int _ {-\infty}^\infty u^2 K _ \ast(u)\thinspace du = 1$, and $R _ {K _ \ast} = \int _ {\vert u\vert \lt \sqrt{5}} K _ \ast(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}\negthinspace\left(1 - \frac{1}{5}\right) = \frac{3\sqrt{5}}{25}$. Assuming $R _ K \lt \infty$ (otherwise $R _ K = \infty \gt R _ {K _ \ast}$ is trivial), linearity (`Theorem A.17`) gives $\int _ {-\infty}^\infty K(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}\negthinspace\left(\int _ {-\infty}^\infty K(u)\thinspace du - \frac{1}{5}\int _ {-\infty}^\infty u^2 K(u)\thinspace du\right) = \frac{3\sqrt{5}}{25} = R _ {K _ \ast}$. Since $K _ \ast(u) - q(u) = 0$ for $\vert u\vert \lt \sqrt{5}$ and $K _ \ast(u) - q(u) = \frac{3}{20\sqrt{5}}(u^2 - 5) \ge 0$ for $\vert u\vert \ge \sqrt{5}$ (strictly ${\gt 0}$ for $\vert u\vert \gt \sqrt{5}$), expanding $\int _ {-\infty}^\infty (K(u) - K _ \ast(u))^2\thinspace du \ge 0$ yields the exact identity $R _ K - R _ {K _ \ast} = \int _ {-\infty}^\infty (K(u) - K _ \ast(u))^2\thinspace du + 2\int _ {-\infty}^\infty K(u)(K _ \ast(u) - q(u))\thinspace du = \int _ {-\infty}^\infty (K(u) - K _ \ast(u))^2\thinspace du + \frac{3}{10\sqrt{5}}\int _ {\vert u\vert \ge \sqrt{5}} (u^2 - 5)K(u)\thinspace du \ge 0$, with equality if and only if $K = K _ \ast$ Lebesgue-a.e. on $ℝ$ (Hodges and Lehmann (1956); Epanechnikov (1969); Tsybakov (2009, Section 1.2.4)).

**Note.** The opening paragraph of Section 17.8 reduces the problem to minimizing kernel roughness. After the efficiency comparison, the book solves the variational problem. Section 17.8 Optimal Kernel. Source passage: Ch_17/Ch_17.md, lines 304-304; proof lines 302-302, 324-344; manuscript p. 344.

**Note (references).** (1) Cline, Daren B. H. (1988): “Admissible kernel estimators of a multivariate density,” *The Annals of Statistics*, 16, 1421-1427. · [DOI 10.1214/aos/1176351046](https://doi.org/10.1214/aos/1176351046) (2) Epanechnikov, V. A. (1969): “Non-parametric estimation of a multivariate probability density,” *Theory of Probability & Its Applications*, 14, 153-158. · [DOI 10.1137/1114019](https://doi.org/10.1137/1114019) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Hodges, Joseph L., Jr. and Erich L. Lehmann (1956): “The efficiency of some nonparametric competitors of the *t*-test,” *Annals of Mathematical Statistics*, 27, 324-335. · [DOI 10.1214/aoms/1177728261](https://doi.org/10.1214/aoms/1177728261) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/IMSEAndEpanechnikov.lean#L557-L672)

---

### Result (17.9 normal reference bandwidth)

**Depends on:** Theorem 17.3, Definition (17.7 roughness of the second derivative), Theorem 17.5, Definition (17.3 common normalized kernels)

**Regime.** Normal reference density with scale σ and a normalized second-order kernel.

**Delivers.** Normal-reference bandwidth and the value of its multiplicative constant for the Gaussian kernel.

**Statement.**
A simple bandwidth selection rule proposed by Silverman (1986) has come to be known as the **reference bandwidth** or **Silverman's Rule-of-Thumb**. It uses the bandwidth (17.11) calculate under the simplifying assumption that the true density $f(x)$ is normal, with a few variations. The rule produces a reasonable bandwidth for many estimation contexts.

The Silverman rule is

$$
    h _ {r}=\sigma C _ {K} n^{-1 / 5} \qquad (17.12)
$$

where $\sigma$ is the standard deviation of the distribution of $X$ and

$$
    C _ {K}=\left(\frac{8 \sqrt{\pi} R _ {K}}{3}\right)^{1 / 5} .
$$

The constant $C _ {K}$ is determined by the kernel. Its values are recorded in Table 17.1.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Proof.**
The Silverman rule is simple to derive. Using change-of-variables you can calculate that when $f(x)=\sigma^{-1} \phi(x / \sigma)$ then $R\left(f^{\prime \prime}\right)=\sigma^{-5} R\left(\phi^{\prime \prime}\right)$. A technical calculation (see Theorem 17.5 below) shows that $R\left(\phi^{\prime \prime}\right)=3 / 8 \sqrt{\pi}$. Together we obtain the reference estimate $R\left(f^{\prime \prime}\right)=\sigma^{-5} 3 / 8 \sqrt{\pi}$. Inserted into (17.11) we obtain (17.12).

For the Gaussian kernel $R _ {K}=1 / 2 \sqrt{\pi}$ so the constant $C _ {K}$ is

$$
    C _ {K}=\left(\frac{8 \sqrt{\pi}}{3} \frac{1}{2 \sqrt{\pi}}\right)^{1 / 5}=\left(\frac{4}{3}\right)^{1 / 5} \simeq 1.059 . \qquad (17.13)
$$

Thus the Silverman rule (17.12) is often written as

$$
    h _ {r}=\sigma 1.06 n^{-1 / 5} . \qquad (17.14)
$$

**Note (addendum).** Mathematical completion: Assumes ${0 \lt \sigma \lt \infty}$ and a normalized second-order kernel satisfying `Definition 17.1` and `Definition 17.2` (cf. Silverman (1986, Section 3.4.2), Li and Racine (2007, Section 1.7), and companion `hansen_2022_econometrics :: Definition (19.9 Rule-of-Thumb bandwidth)`). More generally, for any normal density $f(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$ (`Definition 5.2`) with arbitrary mean $\mu \in ℝ$ and standard deviation ${\sigma \gt 0}$, differentiating twice via `Theorem A.9` yields $f''(x) = \sigma^{-3}\phi''((x - \mu)/\sigma)$, and the location-scale change of variables $z = (x - \mu)/\sigma$ ($dx = \sigma\thinspace dz$) gives $R(f'') = \int _ {-\infty}^\infty \sigma^{-6}(\phi''((x - \mu)/\sigma))^2\thinspace dx = \sigma^{-5}\int _ {-\infty}^\infty (\phi''(z))^2\thinspace dz = \sigma^{-5} R(\phi'')$. Applying `Theorem 17.5` at $m = 2$ ($\mu _ 4 = 3!! = 3$) gives $R(\phi'') = \frac{3}{8\sqrt{\pi}}$, and inserting $R(f'') = \frac{3}{8\sqrt{\pi}}\sigma^{-5}$ into (17.11) yields $h _ r = \sigma(8\sqrt{\pi} R _ K / 3)^{1/5} n^{-1/5}$ (for Gaussian $K = \phi$, $C _ \phi = (4/3)^{1/5} \approx 1.05922$; on the unnormalized $[-1, 1]$ kernel scale of `Definition 17.2`, $C _ {K _ 0} = (8\sqrt{\pi}R _ {K _ 0}/(3\mu _ 2(K _ 0)^2))^{1/5}$, e.g. $C _ {K _ 0} = (40\sqrt{\pi})^{1/5} \approx 2.3449$ for $[-1, 1]$ Epanechnikov). Why (17.14) tends to oversmooth non-normal skewed or multimodal densities follows from curvature bounds: among smooth densities with fixed variance $\sigma^2$, multimodal and heavy-tailed densities exhibit substantially larger $R(f'')$ than $\frac{3}{8\sqrt{\pi}}\sigma^{-5} \approx 0.2116\sigma^{-5}$ (compare Terrell (1990), who establishes the universal lower bound $R(f'') \ge \frac{35}{243}\sigma^{-5} \approx 0.1440\sigma^{-5}$ while skewness and multimodality drive $R(f'') \gg 0.2116\sigma^{-5}$ and hence $h _ 0 \ll h _ r$).

**Note.** The text immediately after (17.12) rescales the normal density, inserts the derivative roughness from Theorem 17.5 and specializes to the Gaussian kernel. Section 17.9 Reference Bandwidth. Source passage: Ch_17/Ch_17.md, lines 350-364; proof lines 366-378; manuscript p. 346.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201) (4) Terrell, George R. (1990): “The maximal smoothing principle in density estimation,” *Journal of the American Statistical Association*, 85, 470-477. · [DOI 10.1080/01621459.1990.10476223](https://doi.org/10.1080/01621459.1990.10476223)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L425-L459)

---

### Definition (17.9 sample reference bandwidth rules)

**Depends on:** Definition 17.3, Definition 17.2, Definition (11.14 robust standard deviation estimator)

**Statement.**
The unknown standard deviation $\sigma$ needs to be replaced with a sample estimator. Using the sample standard deviation $s$ we obtain a classical reference rule for the Gaussian kernel, sometimes referred to as the optimal bandwidth under the assumption of normality:

$$
    h _ {r}=s 1.06 n^{-1 / 5} . \qquad (17.15)
$$

Silverman (1986, Section 3.4.2) recommended the robust estimator $\widetilde{\sigma}$ of Section 11.14. This gives rise to a second form of the reference rule

$$
    h _ {r}=\widetilde{\sigma} 1.06 n^{-1 / 5} . \qquad (17.16)
$$

Silverman (1986) observed that the constant $C _ {K}=1.06$ produces a bandwidth which is a bit too large when the density $f(x)$ is thick-tailed or bimodal. He therefore recommended using a slightly smaller bandwidth in practice, and based on simulation evidence specifically recommended $C _ {K}=0.9$. This leads to a third form of the reference rule

$$
    h _ {r}=0.9 \widetilde{\sigma} n^{-1 / 5} . \qquad (17.17)
$$

This rule (17.17) is popular in package implementations and is commonly known as **Silverman's Rule of Thumb**.

**Note (addendum).** Mathematical completion: Well-posedness as a bandwidth satisfying `Definition 17.3` ($h _ r \gt 0$) requires $n \ge 2$ and $s \gt 0$ in (17.15) (respectively $\widetilde{\sigma} = \min(s, \widehat{R}/1.35) \gt 0$ in (17.16)–(17.17), from `Definition (11.14 interquartile range)` and `Definition (11.14 robust standard deviation estimator)`, where $2\Phi^{-1}(0.75) \approx 1.34898$ is rounded to ${1.35}$; Silverman (1986, Section 3.4.2)). Under `Condition (17.1 density estimation setting)` (i.i.d. draws from a continuous density), $ℙ(s = 0) = 0$ for $n \ge 2$ and $ℙ(\widehat{R} = 0) = 0$ once the sample quartiles use distinct order statistics; on discrete or heavily tied data, however, $\widehat{R} = 0$ can occur even when $s \gt 0$, making $\widetilde{\sigma} = 0$ and causing division by zero in (17.2) unless one falls back to $s$. Crucially for formalization, (17.15)–(17.17) produce *random* data-dependent bandwidths $\widehat{h} _ n$, whereas `Theorem 17.1` through `Theorem 17.8` assume deterministic sequences $h _ n$: when ${0 \lt \sigma \lt \infty}$ and $f$ is continuous and strictly positive at its ${0.25}$ and ${0.75}$ quantiles (`Theorem 7.5` and `Theorem 11.7`), $\widehat{h} _ n / h _ n^\ast \xrightarrow{p} 1$ for a deterministic target $h _ n^\ast = c _ \ast n^{-1/5}$ ($c _ \ast \gt 0$). By the uniform-in-bandwidth empirical-process theory of Einmahl and Mason (2005, Theorem 1) and Einmahl and Mason (2005, Corollary 1), consistency of $\widehat{f} _ {h _ n^\ast}(x)$ transfers to $\widehat{f} _ {\widehat{h} _ n}(x)$; by a direct mean-value expansion for $K \in C^1(ℝ)$ with $u K'(u) \in L^1 \cap L^\infty$, since $\widehat{h} _ n / h _ n^\ast - 1 = O _ p(n^{-1/2})$ when $𝔼[X^4] \lt \infty$ gives $\sqrt{n h _ n^\ast}(\widehat{f} _ {\widehat{h} _ n}(x) - \widehat{f} _ {h _ n^\ast}(x)) = O _ p(n^{-1/2} + \sqrt{n h _ n^\ast} h _ n^{\ast2} n^{-1/2}) = o _ p(1)$, the asymptotic normal distribution of $\widehat{f} _ {h _ n^\ast}(x)$ transfers directly to $\widehat{f} _ {\widehat{h} _ n}(x)$.

**Note.** These feasible versions of the reference bandwidth use the sample standard deviation or the robust scale estimate. The population reference calculation appears in (17.12)–(17.14). Section 17.9 Reference Bandwidth. Source passage: Ch_17/Ch_17.md, lines 382-400; manuscript p. 346.

**Note (references).** (1) Einmahl, U. and Mason, D.M. (2005). "Uniform in bandwidth consistency of kernel-type function estimators." The Annals of Statistics, 33(3), 1380-1403. · [DOI 10.1214/009053605000000129](https://doi.org/10.1214/009053605000000129) (2) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201)

---

### Theorem 17.5

**Depends on:** Definition (17.7 roughness of the second derivative), Definition (5.10 Hermite polynomials), Definition A.9, Theorem 1.11

**Regime.** Deterministic normal-density calculation for every integer m ≥ 0.

**Delivers.** Exact integrated squared mth derivative of the standard normal density in terms of its 2mth moment.

**Statement.**
**Theorem 17.5** For any integer $m \geq 0$,

$$
    R\left(\phi^{(m)}\right)=\frac{\mu _ {2 m}}{2^{m+1} \sqrt{\pi}} \qquad (17.18)
$$

where $\mu _ {2 m}=(2 m-1)!!=𝔼\left[\mathrm{Z}^{2 m}\right]$ is the $2 m^{t h}$ moment of the standard normal density.

**Proof.**
By $m$ applications of integration-by-parts, the fact $\phi^{(2 m)}(x)=H e _ {2 m}(x) \phi(x)$ where $H e _ {2 m}(x)$ is the $2 m^{t h}$ Hermite polynomial (see Section 5.10), the fact $\phi(x)^{2}=\phi(\sqrt{2} x) / \sqrt{2 \pi}$, the change-of-variables $u=x / \sqrt{2}$, an explicit expression for the Hermite polynomial, the normal moment $\int _ {-\infty}^{\infty} u^{2 m j} \phi(u) d u=(2 m-1)!!=(2 m)!/\left(2^{m} m!\right)$ (for the second equality see Section A.3), and the Binomial Theorem (Theorem 1.11), we find

$$
    \begin{aligned}
    R\left(\phi^{(m)}\right) & =\int _ {-\infty}^{\infty} \phi^{(m)}(x) \phi^{(m)}(x) d x \cr
    & =(-1)^{m} \int _ {-\infty}^{\infty} H e _ {2 m}(x) \phi(x)^{2} d x \cr
    & =\frac{(-1)^{m}}{\sqrt{2 \pi}} \int _ {-\infty}^{\infty} H e _ {2 m}(x) \phi(\sqrt{2} x) d x \cr
    & =\frac{(-1)^{m}}{2 \sqrt{\pi}} \int _ {-\infty}^{\infty} H e _ {2 m}(u / \sqrt{2}) \phi(u) d u \cr
    & =\frac{(-1)^{m}}{2 \sqrt{\pi}} \int _ {-\infty}^{\infty} \sum _ {j=0}^{m} \frac{(2 m)!}{j!(2 m-2 j)!2^{m}}(-1)^{j} u^{2 m-2 j} \phi(u) d u \cr
    & =\frac{(-1)^{m}(2 m)!}{2^{2 m+1} m!\sqrt{\pi}} \sum _ {j=0}^{m} \frac{m!}{j!(m-j)!}(-1)^{j} \cr
    & =\frac{(2 m)!}{2^{2 m+1} m!\sqrt{\pi}} \cr
    & =\frac{\mu _ {2 m}}{2^{m+1} \sqrt{\pi}}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** The proof says u = x/√2, while the integral with Hermite argument u/√2 uses u = √2 x.

**Note (printed slip).** In the proof, the normal-moment integral prints the exponent ${2}m j$; its right-hand side $(2m-1)!!$ is the moment of order ${2}m$ (read $u^{2m}$).

**Note (addendum).** The penultimate binomial calculation sums alternating binomial coefficients, which sum to zero for m > 0. Integrating the preceding even powers supplies a factor 2ʲ inside the sum, and the printed positive next equality does not follow without it.

**Note (addendum).** Mathematical completion (audit of printed proof slips and complete proofs of (17.18)): Adopt the standard convention $(-1)!! := 1$ so $\mu _ 0 = 𝔼[Z^0] = 1$ at $m = 0$ (`Theorem 5.6` and `Result (A.3 double factorial identities)`). Note three printed slips in the proof of Theorem 17.5 in Section 17.16: (i) the prose writes $\text{"}u = x/\sqrt{2}$\", whereas the fourth line of the display correctly substitutes $u = \sqrt{2}x$ ($x = u/\sqrt{2}$, $dx = 2^{-1/2}\thinspace du$); (ii) the prose writes $\text{"}\int _ {-\infty}^\infty u^{2mj}\phi(u)\thinspace du$\" with an extraneous $j$ in the exponent instead of $\int _ {-\infty}^\infty u^{2m}\phi(u)\thinspace du = (2m - 1)!!$; and (iii) in the sixth line of the display, substituting $\int _ {-\infty}^\infty u^{2m-2j}\phi(u)\thinspace du = \frac{(2m - 2j)!}{2^{m-j}(m - j)!}$ into the fifth line leaves a factor $2^j$ inside the sum, giving $\sum _ {j=0}^m \frac{m!}{j!(m-j)!}(-2)^j = (1 - 2)^m = (-1)^m$ rather than the printed $\sum _ {j=0}^m \frac{m!}{j!(m-j)!}(-1)^j$ (which actually equals $(1 - 1)^m = 0$ for every $m \ge 1$!). *Corrected Hermite proof*: By `Definition (5.10 Hermite polynomials)`, $\phi^{(k)}(x) = (-1)^k He _ k(x)\phi(x)$ has super-exponential decay as $\vert x\vert \to \infty$, so all boundary terms $[\phi^{(m+k-1)}(x)\phi^{(m-k)}(x)] _ {-\infty}^\infty$ ($1 \le k \le m$) vanish in $m$-fold integration by parts (`Theorem A.21`), yielding $R(\phi^{(m)}) = (-1)^m \int _ {-\infty}^\infty \phi^{(2m)}(x)\phi(x)\thinspace dx = (-1)^m \int _ {-\infty}^\infty He _ {2m}(x)\phi(x)^2\thinspace dx$. Using $\phi(x)^2 = (2\pi)^{-1}e^{-x^2} = (2\pi)^{-1/2}\phi(\sqrt{2}x)$ and substituting $u = \sqrt{2}x$ ($dx = 2^{-1/2}\thinspace du$) gives $R(\phi^{(m)}) = \frac{(-1)^m}{2\sqrt{\pi}}\int _ {-\infty}^\infty He _ {2m}(u/\sqrt{2})\phi(u)\thinspace du$. Inserting $He _ {2m}(u/\sqrt{2}) = (2m)!\sum _ {j=0}^m \frac{(-1)^j}{j!(2m-2j)!2^j}\negthinspace\left(\frac{u}{\sqrt{2}}\right)^{2m-2j} = \frac{(2m)!}{2^m}\sum _ {j=0}^m \frac{(-1)^j}{j!(2m-2j)!} u^{2m-2j}$ from `Definition (5.10 Hermite polynomials)` and integrating term-by-term via `Theorem A.17` and `Theorem 5.6` ($\int _ {-\infty}^\infty u^{2m-2j}\phi(u)\thinspace du = \frac{(2m-2j)!}{2^{m-j}(m-j)!}$) yields $R(\phi^{(m)}) = \frac{(-1)^m(2m)!}{2^{2m+1}m!\sqrt{\pi}}\sum _ {j=0}^m \binom{m}{j}(-2)^j$. By `Theorem 1.11` (Binomial Theorem), $\sum _ {j=0}^m \binom{m}{j}1^{m-j}(-2)^j = (1 - 2)^m = (-1)^m$, so $(-1)^m(-1)^m = 1$ and $R(\phi^{(m)}) = \frac{(2m)!}{2^{2m+1}m!\sqrt{\pi}} = \frac{\mu _ {2m}}{2^{m+1}\sqrt{\pi}}$. *Alternative two-line Fourier–Plancherel proof*: By Bass (2024, Proposition 16.3) and Bass (2024, Proposition 16.5), $\widehat{\phi^{(m)}}(\xi) = (-i\xi)^m e^{-\xi^2/2}$, so Plancherel's theorem for $L^1 \cap L^2$ functions (Tsybakov (2009, Section 1.3)) and $u = \sqrt{2}\xi$ immediately give $R(\phi^{(m)}) = \frac{1}{2\pi}\int _ {-\infty}^\infty \xi^{2m}e^{-\xi^2}\thinspace d\xi = \frac{1}{2\sqrt{\pi}}\int _ {-\infty}^\infty (u/\sqrt{2})^{2m}\phi(u)\thinspace du = \frac{\mu _ {2m}}{2^{m+1}\sqrt{\pi}}$.

**Note.** Section 17.9 Reference Bandwidth. Source passage: Ch_17/Ch_17.md, lines 406-412; proof lines 665-680; manuscript p. 347.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L219-L347)

---

### Definition (17.10 integrated squared density derivative)

**Depends on:** none

**Statement.**
Consider the general problem of estimation of $S _ {m}=\int _ {-\infty}^{\infty}\left(f^{(m)}(x)\right)^{2} d x$ for some integer $m \geq 0$.

**Note (addendum).** Mathematical completion: Well-posedness requires $f$ to belong to the Sobolev space $H^m(ℝ) = W^{m,2}(ℝ)$ (Tsybakov (2009, Definition 1.5)): for $m = 0$, $f^{(0)} = f \in L^2(ℝ)$ with $S _ 0 = R(f)$; for $m \ge 1$, $f, f', \dots, f^{(m-1)}$ are locally absolutely continuous on $ℝ$ and $f^{(m)} \in L^2(ℝ)$ (so $S _ 2 = R(f''){}$). For every probability density $f \in H^m(ℝ)$, strict positivity $S _ m \gt 0$ holds: if $S _ m = 0$, then $f^{(m)} = 0$ Lebesgue-a.e., which by $m$ applications of `Theorem A.20` implies that $f$ is a polynomial of degree at most $m - 1$ on $ℝ$, incompatible with $f \ge 0$ and $\int _ {-\infty}^\infty f(x)\thinspace dx = 1$.

**Note.** Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 420-420; manuscript p. 347.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

[Previous part](part_01.md) · [Next part](part_03.md)
