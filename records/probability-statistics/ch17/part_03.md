[Probability and Statistics: records](../README.md) / [`ch17`](../ch17.md) / part 3 of 3

### Result (17.10 roughness as a derivative expectation)

**Depends on:** Definition (17.10 integrated squared density derivative)

**Regime.** Density f and integer m ≥ 0 in the section’s repeated integration-by-parts calculation.

**Delivers.** Representation of derivative roughness by the expectation of an even-order derivative.

**Statement.**

$$
    S _ {m}=(-1)^{m} \int _ {-\infty}^{\infty} f^{(2 m)}(x) f(x) d x=(-1)^{m} 𝔼\left[f^{(2 m)}(X)\right]
$$

**Proof.**
By $m$ applications of integration-by-parts we can calculate that

$$
    S _ {m}=(-1)^{m} \int _ {-\infty}^{\infty} f^{(2 m)}(x) f(x) d x=(-1)^{m} 𝔼\left[f^{(2 m)}(X)\right]
$$

where the second equality uses the fact that $f(x)$ is the density of $X$.

**Note (addendum).** Mathematical completion: At $m = 0$, $S _ 0 = \int _ {-\infty}^\infty f(x)^2\thinspace dx = 𝔼[f(X)]$ holds for every density $f \in L^2(ℝ)$ without integration by parts. For $m \ge 1$, the $m$-fold integration-by-parts identity (`Theorem A.21`) requires stronger regularity than $S _ m \lt \infty$ alone: assume $f \in C^{2m-1}(ℝ)$ with locally absolutely continuous $f^{(2m-1)}$ on $ℝ$, $f^{(m)} \in L^2(ℝ)$, $f^{(2m)} f \in L^1(ℝ)$ (so $𝔼\vert f^{(2m)}(X)\vert = \int _ {-\infty}^\infty \vert f^{(2m)}(x)\vert f(x)\thinspace dx \lt \infty$ by `Definition 2.12`), and vanishing boundary pairings $\lim _ {j \to \infty}[f^{(m+k-1)}(x)f^{(m-k)}(x)] _ {A _ j}^{B _ j} = 0$ for $k = 1, \dots, m$ along sequences $A _ j \to -\infty$, $B _ j \to +\infty$ (which holds automatically whenever $f^{(r)} \in L^2(ℝ)$ for all $0 \le r \le 2m - 1$, since $\sum _ {k=1}^m \vert f^{(m+k-1)}(x)f^{(m-k)}(x)\vert \in L^1(ℝ)$ forces sequences of endpoints where the integrand tends to ${0}$). Without global $C^{2m-1}$ smoothness the identity fails even in sign: for the Laplace density $f(x) = \frac{1}{2}e^{-\vert x\vert}$ at $m = 1$, $f'(x) = -\frac{1}{2}\mathop{\mathrm{sgn}}\nolimits(x)e^{-\vert x\vert} \in L^2(ℝ)$ gives $S _ 1 = \int _ {-\infty}^\infty (f'(x))^2\thinspace dx = +\frac{1}{4}$, whereas on $ℝ \setminus \lbrace0\rbrace$ the classical second derivative is $f''(x) = \frac{1}{2}e^{-\vert x\vert}$, giving $(-1)^1\int _ {ℝ\setminus\lbrace0\rbrace} f''(x)f(x)\thinspace dx = -\frac{1}{4} \ne S _ 1$ because the kink jump $\Delta f'(0) = -1$ contributes $-\Delta f'(0)f(0) = +\frac{1}{2}$ at $x = 0$.

**Note.** The integral identity and the adjoining sentences give the book’s integration-by-parts argument and its conversion to an expectation. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 423-425; proof lines 421-427; manuscript p. 347.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L63-L111). Also: [`result_17_10_roughness_derivative_expectation_zero`](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L113-L128)

---

### Definition (17.10 derivative roughness estimator)

**Depends on:** Definition (17.10 integrated squared density derivative), Definition (17.3 kernel density estimator), Definition (17.3 common normalized kernels)

**Statement.**
Let $\widehat{f}(x)=\left(n b _ {m}\right)^{-1} \sum _ {i=1}^{n} \phi\left(\left(X _ {i}-x\right) / b _ {m}\right)$ be a kernel density estimator using the Gaussian kernel and bandwidth $b _ {m}$. An estimator of $f^{(2 m)}(x)$ is

$$
    \widehat{f}^{(2 m)}(x)=\frac{1}{n b _ {m}^{2 m+1}} \sum _ {i=1}^{n} \phi^{(2 m)}\left(\frac{X _ {i}-x}{b _ {m}}\right) .
$$

A nonparametric estimator of $S _ {m}$ is

$$
    \widehat{S} _ {m}\left(b _ {m}\right)=\frac{(-1)^{m}}{n} \sum _ {i=1}^{n} \widehat{f}^{(2 m)}\left(X _ {i}\right)=\frac{(-1)^{m}}{n^{2} b _ {m}^{2 m+1}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} \phi^{(2 m)}\left(\frac{X _ {i}-X _ {j}}{b _ {m}}\right) .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and $b _ m \gt 0$. Differentiating $\widehat{f}(x) = (n b _ m)^{-1}\sum _ {i=1}^n \phi((X _ i - x)/b _ m)$ ${2}m$ times with respect to $x$ via `Theorem A.9` and `Theorem A.11` produces $(-1/b _ m)^{2m} = +b _ m^{-2m}$ with no sign flip because ${2}m$ is even (whereas odd-order derivative estimators acquire a minus sign), and $\phi^{(2m)}(-u) = \phi^{(2m)}(u)$ makes the double sum symmetric in $(i, j)$ (Jones and Sheather (1991)). Moreover, writing the $\mathrm{N}(0, b _ m^2)$ kernel $b _ m^{-1}\phi((x - y)/b _ m)$ as the Gaussian semigroup convolution $\int _ {-\infty}^\infty \eta^{-1}\phi((x - t)/\eta)\eta^{-1}\phi((y - t)/\eta)\thinspace dt$ of two $\mathrm{N}(0, \eta^2)$ densities with $\eta := b _ m / \sqrt{2}$ (`Theorem 5.15`), differentiating under the integral sign (`Theorem A.22`), and integrating by parts $m$ times (`Theorem A.21` and `Theorem A.23`) yields the exact algebraic identity $\widehat{S} _ m(b _ m) = \int _ {-\infty}^\infty \bigl(\widehat{f} _ {b _ m/\sqrt{2}}^{(m)}(t)\bigr)^2\thinspace dt \gt 0$, proving that $\widehat{S} _ m(b _ m)$ is strictly positive on *every* sample $(X _ 1, \dots, X _ n) \in ℝ^n$ for every integer $m \ge 0$ and every $b _ m \gt 0$.

**Note.** The preceding integration-by-parts identity motivates averaging the estimated even derivative at the sample observations. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 428-438; manuscript p. 347.

**Note (references).** (1) Jones, M. C. and S. J. Sheather (1991): “Using non-stochastic terms to advantage in kernel-based estimation of integrated squared density derivatives,” *Statistics and Probability Letters*, 11, 511-514. · [DOI 10.1016/0167-7152(91)90116-9](https://doi.org/10.1016/0167-7152%2891%2990116-9)

---

### Result (17.10 MSE-optimal pilot bandwidth)

**Depends on:** Definition (17.10 derivative roughness estimator), Definition (17.10 integrated squared density derivative)

**Regime.** Gaussian-kernel estimation of the integrated squared mth density derivative, m a nonnegative integer.

**Delivers.** MSE-optimal pilot bandwidth as a function of the next derivative roughness.

**Statement.**
Jones and Sheather (1991) calculated that the MSE-optimal bandwith $b _ {m}$ for the estimator $\widehat{S} _ {m}$ is

$$
    b _ {m}=\left(\sqrt{\frac{2}{\pi}} \frac{\mu _ {2 m}}{S _ {m+1}}\right)^{1 /(3+2 m)} n^{-1 /(3+2 m)} \qquad (17.19)
$$

**Proof.** Not proved in source. The book says: “Jones and Sheather (1991) calculated that the MSE-optimal bandwith $b _ {m}$ for the estimator $\widehat{S} _ {m}$ is” and gives (17.19).

**Note (addendum).** Mathematical completion (omitted proof of (17.19)): Following Jones and Sheather (1991) (see also Hall and Marron (1987)), assume $X _ 1, \dots, X _ n$ are i.i.d. ($n \ge 2$) with bounded density $f \in C^{2m+2}(ℝ)$ satisfying $0 \lt S _ {m+1} \lt \infty$, $f^{(2m+2)}f \in L^1(ℝ)$, $\mathop{\mathrm{var}}\nolimits[f^{(2m)}(X _ 1)] \lt \infty$, and vanishing integration-by-parts boundary pairings up to order ${2}m + 2$. Decompose $\widehat{S} _ m(b)$ into its $n$ diagonal terms ($i = j$) and $n(n - 1)$ off-diagonal pairs ($i \ne j$): $\widehat{S} _ m(b) = \frac{(-1)^m\phi^{(2m)}(0)}{n b^{2m+1}} + \frac{n - 1}{n}U _ n(b)$, where $U _ n(b) := \binom{n}{2}^{-1}\sum _ {1 \le i \lt j \le n} H _ b(X _ i, X _ j)$ is a symmetric degree-2 U-statistic with kernel $H _ b(x, y) := (-1)^m b^{-(2m+1)}\phi^{(2m)}((x - y)/b)$. (1) *Bias cancellation*: By `Definition (5.10 Hermite polynomials)`, $\phi^{(2m)}(0) = (-1)^{2m}He _ {2m}(0)\phi(0) = (-1)^m\frac{(2m)!}{2^m m!}\frac{1}{\sqrt{2\pi}} = (-1)^m\frac{\mu _ {2m}}{\sqrt{2\pi}}$, so the diagonal self-pairing contributes $+\frac{\mu _ {2m}}{\sqrt{2\pi}\thinspace n b^{2m+1}} \gt 0$. For $i \ne j$, integrating by parts ${2}m$ times in $y$ (`Theorem A.21`), substituting $y = x + b u$, and expanding $f^{(2m)}(x + b u)$ to second order as $b \to 0$ (justified in integrated form: moving $m$ derivatives back by parts gives $𝔼[H _ b(X _ 1, X _ 2)] = \int _ {-\infty}^\infty \phi(u)\int _ {-\infty}^\infty f^{(m)}(x)f^{(m)}(x + bu)\thinspace dx\thinspace du$, and $L^2$ continuity of translation of $f^{(m+1)}$ gives the $o(b^2)$; `Theorem 17.1` is pointwise and assumes `Condition (17.16 bounded kernel support)`, which excludes $K = \phi$) gives $𝔼[H _ b(X _ 1, X _ 2)]$ ${} = (-1)^m\int _ {-\infty}^\infty f(x)\negthinspace\left(\int _ {-\infty}^\infty \phi(u)f^{(2m)}(x + bu)\thinspace du\right)\negthinspace dx$ ${} = (-1)^m\int _ {-\infty}^\infty f(x)\negthinspace\left(f^{(2m)}(x) + \frac{1}{2}b^2 f^{(2m+2)}(x) + o(b^2)\right)\negthinspace dx$ ${} = S _ m - \frac{1}{2}S _ {m+1}b^2 + o(b^2)$, because `Result (17.10 roughness as a derivative expectation)` at $m + 1$ gives $(-1)^m\int _ {-\infty}^\infty f^{(2m+2)}(x)f(x)\thinspace dx = (-1)^{2m+1}S _ {m+1} = -S _ {m+1} \lt 0$ (opposite in sign to the diagonal bias!). Hence $\mathop{\mathrm{bias}}\nolimits[\widehat{S} _ m(b)] = \frac{\mu _ {2m}}{\sqrt{2\pi}\thinspace n b^{2m+1}} - \left(1 - \frac{1}{n}\right)\frac{1}{2}S _ {m+1}b^2 + o(b^2) - \frac{S _ m}{n}$. (2) *Exact U-statistic variance*: By Hoeffding's exact $\text{degree-}k$ U-statistic variance theorem at $k = 2$ in Lee (1990, Theorem 1.3.3) (cf. variable-kernel H-decomposition in Li and Racine (2007, Lemma A.15)), $\mathop{\mathrm{var}}\nolimits[U _ n(b)] = \binom{n}{2}^{-1}\bigl(2(n - 2)\sigma _ {1,b}^2 + \sigma _ {2,b}^2\bigr)$, where $\sigma _ {1,b}^2 = \mathop{\mathrm{var}}\nolimits[𝔼[H _ b(X _ 1, X _ 2) \mid X _ 1]] = \mathop{\mathrm{var}}\nolimits[f^{(2m)}(X _ 1)] + O(b^2)$ and $\sigma _ {2,b}^2 = \mathop{\mathrm{var}}\nolimits[H _ b(X _ 1, X _ 2)] \le 𝔼[H _ b(X _ 1, X _ 2)^2] = b^{-(4m+1)}R(\phi^{(2m)})S _ 0 + o(b^{-(4m+1)})$, yielding $\mathop{\mathrm{var}}\nolimits[\widehat{S} _ m(b)] = \frac{4}{n}\mathop{\mathrm{var}}\nolimits[f^{(2m)}(X _ 1)] + O(n^{-1}b^2 + n^{-2}b^{-(4m+1)})$. (3) *MSE minimization*: Along $b = c n^{-1/(3+2m)}$ ($c \gt 0$), the $b$-dependent variance terms have orders $n^{-1}b^2 \asymp n^{-(5+2m)/(3+2m)}$ and $n^{-2}b^{-(4m+1)} \asymp n^{-2 + (4m+1)/(3+2m)} = n^{-5/(3+2m)}$, both strictly $o(n^{-4/(3+2m)})$ (while $\frac{4}{n}\mathop{\mathrm{var}}\nolimits[f^{(2m)}(X _ 1)]$ does not depend on $b$, and for $m \ge 1$ is itself $O(n^{-1}) = o(n^{-4/(3+2m)}){}$), whereas $(\mathop{\mathrm{bias}}\nolimits[\widehat{S} _ m(b)])^2 = \left(\frac{\mu _ {2m}}{\sqrt{2\pi}\thinspace c^{2m+1}} - \frac{1}{2}S _ {m+1}c^2\right)^2 n^{-4/(3+2m)} + o(n^{-4/(3+2m)})$ (and any bandwidth with $b n^{1/(3+2m)} \to 0$ or $\infty$ produces squared bias $\gg n^{-4/(3+2m)}$). Equating the two opposite-signed leading bias terms $\frac{\mu _ {2m}}{\sqrt{2\pi}\thinspace n b^{2m+1}} = \frac{1}{2}S _ {m+1}b^2$ uniquely cancels the $O(n^{-4/(3+2m)})$ squared bias to zero and yields $b _ m^{3+2m} = \sqrt{\frac{2}{\pi}}\frac{\mu _ {2m}}{S _ {m+1}}n^{-1}$, proving (17.19).

**Note.** The even normal moment in the numerator is defined after (17.19) and in Theorem 17.5. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 440-444; manuscript p. 347.

**Note (references).** (1) Jones, M. C. and S. J. Sheather (1991): “Using non-stochastic terms to advantage in kernel-based estimation of integrated squared density derivatives,” *Statistics and Probability Letters*, 11, 511-514. · [DOI 10.1016/0167-7152(91)90116-9](https://doi.org/10.1016/0167-7152%2891%2990116-9) (2) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/PilotBandwidthAsymptotics.lean#L417-L570)

---

### Result (17.10 normal-reference pilot bandwidths)

**Depends on:** Result (17.10 MSE-optimal pilot bandwidth), Theorem 17.5, Definition (17.10 derivative roughness estimator)

**Regime.** Normal reference with scale σ for estimating derivative roughness using a Gaussian kernel.

**Delivers.** Reference pilot bandwidths for the second and third density-derivative roughness estimators.

**Statement.**
Used for estimation of $S _ {m}$ we obtain the feasible estimator $\widetilde{S} _ {m}=\widehat{S} _ {m}\left(\widetilde{b} _ {m}\right)$. It turns out that two reference bandwidths of interest are

$$
    \widetilde{b} _ {2}=1.24 \sigma n^{-1 / 7}
$$

and

$$
    \widetilde{b} _ {3}=1.23 \sigma n^{-1 / 9}
$$

for $\widetilde{S} _ {2}$ and $\widetilde{S} _ {3}$.

**Referenced equations:**

$$
    b _ {m}=\left(\sqrt{\frac{2}{\pi}} \frac{\mu _ {2 m}}{S _ {m+1}}\right)^{1 /(3+2 m)} n^{-1 /(3+2 m)} \qquad (17.19)
$$

**Proof.**
where $\mu _ {2 m}=(2 m-1)!!$. The bandwidth (17.19) depends on the unknown $S _ {m+1}$. One solution is to replace $S _ {m+1}$ with a reference estimate. Given Theorem 17.5 this is $S _ {m+1}=\sigma^{-3-2 m} \mu _ {2 m+2} / 2^{m+2} \sqrt{\pi}$. Substituted into (17.19) and simplifying we obtain the reference bandwidth

$$
    \widetilde{b} _ {m}=\sigma\left(\frac{2^{m+5 / 2}}{2 m+1}\right)^{1 /(3+2 m)} n^{-1 /(3+2 m)} .
$$

**Note (addendum).** Mathematical completion: Assumes ${0 \lt \sigma \lt \infty}$. For $f(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$ ($\mu \in ℝ$, ${\sigma \gt 0}$), $f^{(m+1)}(x) = \sigma^{-(m+2)}\phi^{(m+1)}((x - \mu)/\sigma)$, so $z = (x - \mu)/\sigma$ ($dx = \sigma\thinspace dz$) and `Theorem 17.5` give $S _ {m+1} = \sigma^{-(3+2m)}R(\phi^{(m+1)}) = \sigma^{-(3+2m)}\frac{\mu _ {2m+2}}{2^{m+2}\sqrt{\pi}}$. Using the odd-double-factorial recurrence $\mu _ {2m+2} = (2m + 1)!! = (2m + 1)(2m - 1)!! = (2m + 1)\mu _ {2m}$ from `Result (A.3 double factorial identities)`, substituting into (17.19) simplifies $\sqrt{\frac{2}{\pi}}\frac{\mu _ {2m}}{S _ {m+1}} = \sigma^{3+2m}\frac{\sqrt{2}}{\sqrt{\pi}}\frac{2^{m+2}\sqrt{\pi}}{2m + 1} = \sigma^{3+2m}\frac{2^{m+5/2}}{2m + 1}$, yielding $\widetilde{b} _ m$ upon taking the $(3 + 2m)^{\text{th}}$ root. At $m = 2$ and $m = 3$, the exact constants are $(16\sqrt{2}/5)^{1/7} \approx 1.240699$ and $(32\sqrt{2}/7)^{1/9} \approx 1.230447$; in feasible data-dependent implementation, the unknown population $\sigma$ in $\widetilde{b} _ 2$ and $\widetilde{b} _ 3$ must also be replaced by a positive sample scale estimator $\widehat{\sigma} \gt 0$ (such as $s$ or $\widetilde{\sigma}$ in `Definition (11.14 robust standard deviation estimator)`).

**Note.** The immediately preceding paragraph substitutes the normal reference value from Theorem 17.5 into (17.19) and gives the general pilot formula. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 452-464; proof lines 446-450; manuscript p. 347.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L461-L525)

---

### Definition (17.10 plug-in bandwidth)

**Depends on:** Definition (17.10 integrated squared density derivative), Definition (17.10 derivative roughness estimator)

**Statement.**
A **plug-in bandwidth** $h$ is obtained by replacing the unknown $S _ {2}=R\left(f^{\prime \prime}\right)$ in (17.11) with $\widetilde{S} _ {2}$. Its performance, however, depends critically on the preliminary bandwidth $b _ {2}$ which depends on the reference rule estimator $\widetilde{S} _ {3}$.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Note (addendum).** Mathematical completion: Making $\widetilde{S} _ 2 = \widehat{S} _ 2(\widetilde{b} _ 2)$ genuinely data-dependent requires replacing the unknown $\sigma$ inside $\widetilde{b} _ 2 = 1.24\sigma n^{-1/7}$ with a positive sample scale estimator $\widehat{\sigma} \gt 0$ (cf. Park and Marron (1990) and Li and Racine (2007, Section 1.7)). Once $\widetilde{b} _ 2 \gt 0$, the Gaussian semigroup convolution identity $\widetilde{S} _ 2 = \int _ {-\infty}^\infty \bigl(\widehat{f} _ {\widetilde{b} _ 2/\sqrt{2}}''(t)\bigr)^2\thinspace dt \gt 0$ from `Definition (17.10 derivative roughness estimator)` guarantees that $\widetilde{S} _ 2$ is strictly positive on every sample, so the plug-in bandwidth $h = (R _ K / \widetilde{S} _ 2)^{1/5} n^{-1/5} \gt 0$ is always well-defined without division by zero or sign failure.

**Note.** The reference estimates with tildes are defined in Section 17.10 below (17.19). Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 466-466; manuscript p. 348.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Park, Byeong U. and J. S. Marron (1990): “Comparison of data-driven bandwidth selectors,” *Journal of the American Statistical Association*, 85, 66-72. · [DOI 10.1080/01621459.1990.10475307](https://doi.org/10.1080/01621459.1990.10475307)

---

### Procedure (17.10 Sheather-Jones bandwidth)

**Depends on:** Definition (17.10 plug-in bandwidth), Result (17.10 MSE-optimal pilot bandwidth), Result (17.10 normal-reference pilot bandwidths), Definition (17.10 derivative roughness estimator), Theorem 17.3

**Statement.**
Sheather and Jones (1991) improved on the plug-in bandwidth with the following algorithm which takes into account the interactions between $h$ and $b _ {2}$. Take the two equations for optimal $h$ and $b _ {2}$ with $S _ {2}$ and $S _ {3}$ replaced with the reference estimates $\widetilde{S} _ {2}$ and $\widetilde{S} _ {3}$

$$
    \begin{aligned}
    h & =\left(\frac{R _ {K}}{\widetilde{S} _ {2}}\right)^{1 / 5} n^{-1 / 5} \cr
    b _ {2} & =\left(\sqrt{\frac{2}{\pi}} \frac{3}{\widetilde{S} _ {3}}\right)^{1 / 7} n^{-1 / 7} .
    \end{aligned}
$$

Solve the first equation for $n$ and plug it into the second equation, viewing it as a function of $h$. We obtain

$$
    b _ {2}(h)=\left(\sqrt{\frac{2}{\pi}} \frac{3}{R _ {K}} \frac{\widetilde{S} _ {2}}{\widetilde{S} _ {3}}\right)^{1 / 7} h^{5 / 7} .
$$

Now use $\widetilde{b} _ {2}(h)$ to make the estimator $\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)$ a function of $h$. Find the $h$ which is the solution to the equation

$$
    h=\left(\frac{R _ {K}}{\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.20)
$$

The solution for $h$ must be found numerically but it is fast to solve by the Newton-Raphson method. Theoretical and simulation analysis have shown that the resulting bandwidth $h$ and density estimator $\widehat{f}(x)$ perform quite well in a range of contexts.

When the kernel $K(u)$ is Gaussian the relevant formulae are

$$
    b _ {2}(h)=1.357\left(\frac{\widetilde{S} _ {2}}{\widetilde{S} _ {3}}\right)^{1 / 7} h^{5 / 7}
$$

and

$$
    h=\frac{0.776}{\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)^{1 / 5}} n^{-1 / 5} .
$$

**Note (printed slip).** The pilot displayed as b₂(h) is called b̃₂(h) in the next sentence and in (17.20). Both denote the same pilot in this algorithm.

**Note (addendum).** Mathematical completion: Solving $h = (R _ K / \widetilde{S} _ 2)^{1/5}n^{-1/5}$ gives $n^{-1} = (\widetilde{S} _ 2 / R _ K)h^5$, which inserted into $b _ 2 = (\sqrt{2/\pi}\thinspace3 / \widetilde{S} _ 3)^{1/7}n^{-1/7}$ ($\mu _ 4 = 3$) yields $b _ 2(h) = \bigl(\sqrt{2/\pi}(3/R _ K)(\widetilde{S} _ 2/\widetilde{S} _ 3)\bigr)^{1/7}h^{5/7}$; for the Gaussian kernel $K = \phi$, $R _ \phi = (2\sqrt{\pi})^{-1}$ gives the exact factors $(6\sqrt{2})^{1/7} = 72^{1/14} \approx 1.357271$ and $R _ \phi^{1/5} = (2\sqrt{\pi})^{-1/5} = (4\pi)^{-1/10} \approx 0.776388$ (rounded in the text to ${1.357}$ and ${0.776}$; Sheather and Jones (1991)). Provided a positive sample scale estimate $\widehat{\sigma} \gt 0$ is inserted into $\widetilde{b} _ 2$ and $\widetilde{b} _ 3$, we have $\widetilde{S} _ 2, \widetilde{S} _ 3 \gt 0$, so $c := \bigl(\sqrt{2/\pi}(3/R _ K)(\widetilde{S} _ 2/\widetilde{S} _ 3)\bigr)^{1/7} \gt 0$ and $\widehat{S} _ 2(b) \gt 0$ for all $b \gt 0$. Rewriting the fixed-point equation (17.20) as $\Psi(h) := h^5 \widehat{S} _ 2(c h^{5/7}) - R _ K / n = 0$, observe that $\Psi \in C^\infty((0, \infty))$ with $h^5 \widehat{S} _ 2(c h^{5/7}) = c^{-5}h^{10/7}\cdot\frac{1}{n^2}\sum _ {i=1}^n\sum _ {j=1}^n \phi^{(4)}\negthinspace\left(\frac{X _ i - X _ j}{c h^{5/7}}\right)$; because $\phi^{(4)}(u) = (u^4 - 6u^2 + 3)\phi(u)$ is bounded on $ℝ$ with $\phi^{(4)}(0) = 3/\sqrt{2\pi} \gt 0$, we have $\lim _ {h \to 0^+}\Psi(h) = -R _ K / n \lt 0$ and $\Psi(h) \sim \frac{3 c^{-5}}{\sqrt{2\pi}}h^{10/7} \to +\infty$ as $h \to +\infty$, so the Intermediate Value Theorem guarantees that (17.20) admits at least one positive root $h \in (0, \infty)$ on every sample (note that $\Psi$ need not be globally monotone on strongly clustered samples, where Sheather and Jones (1991) select the largest root via safeguarded root-bracketing on $(0, \infty){}$). Under smooth $f$, Sheather and Jones (1991) prove the rapid relative convergence rate $\widehat{h} _ {\mathrm{SJ}} / h _ 0 - 1 = O _ p(n^{-5/14})$ (refined to $O _ p(n^{-1/2})$ via higher-order bias correction in Hall, Sheather, Jones, and Marron (1991)), substantially faster than the $O _ p(n^{-1/10})$ relative rate of least-squares cross-validation (Tsybakov (2009, Proposition 1.9), Hall and Marron (1987); cf. Härdle, Hall, and Marron (1988, Theorem 1)), while Einmahl and Mason (2005, Theorem 1) and Einmahl and Mason (2005, Corollary 1) transfer consistency, and the mean-value expansion of `Definition (17.9 sample reference bandwidth rules)` (with the relative rate $O _ p(n^{-5/14})$ in place of $O _ p(n^{-1/2}){}$) transfers asymptotic normality, from $h _ 0$ to $\widehat{h} _ {\mathrm{SJ}}$.

**Note.** The book gives the two bandwidth equations, eliminates sample size, then solves (17.20) numerically. The final two displays specialize the procedure to a Gaussian kernel. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 468-501; manuscript p. 348.

**Note (references).** (1) Einmahl, U. and Mason, D.M. (2005). "Uniform in bandwidth consistency of kernel-type function estimators." The Annals of Statistics, 33(3), 1380-1403. · [DOI 10.1214/009053605000000129](https://doi.org/10.1214/009053605000000129) (2) Hall, Peter, Simon J. Sheather, M. C. Jones, and J. S. Marron (1991): “On optimal data-based bandwidth selection in kernel density estimation,” *Biometrika*, 78, 263-269. · [DOI 10.1093/biomet/78.2.263](https://doi.org/10.1093/biomet/78.2.263) (3) Härdle, W., P. Hall and J. S. Marron (1988), "How far are automatically chosen regression smoothing parameters from their optimum?" Journal of the American Statistical Association, 83(401), 86-95. · [DOI 10.1080/01621459.1988.10478568](https://doi.org/10.1080/01621459.1988.10478568) (4) Sheather, Simon J. and M. C. Jones (1991): “A reliable data-based bandwidth selection method for kernel density estimation,” *Journal of the Royal Statistical Society*, *Series B*, 53, 683-690. · [DOI 10.1111/j.2517-6161.1991.tb01857.x](https://doi.org/10.1111/j.2517-6161.1991.tb01857.x) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Procedure (17.11 comparing candidate bandwidths)

**Depends on:** Definition (17.3 kernel density estimator), Definition 17.3

**Statement.**
In general it is advisable to try several bandwidths and use judgment. Estimate the density function using each bandwidth. Plot the results and compare. Select your density estimator based on the evidence, your purpose for estimation, and your judgment.

If you are working in a package which only produces one bandwith rule (such as Stata) then it is advisable to experiment by trying alternative bandwidths obtained by adding and subtracting modest deviations (e.g. 20-30\%) and then assess the density plots obtained.

**Note.** Section 17.11 gives the comparison steps before the wage illustration and the suggested perturbations of a single default after it. Section 17.11 Recommendations for Bandwidth Selection. Source passage: Ch_17/Ch_17.md, lines 505-505, 525-525; manuscript p. 348-349.

---

### Theorem 17.6

**Depends on:** Definition (17.3 kernel density estimator), Theorem 17.1, Theorem 17.2

**Regime.** i.i.d. observations, local continuity of f, h tending to zero and nh tending to infinity. inherited: Condition (17.1 density estimation setting).

**Delivers.** Pointwise convergence in probability of the kernel density estimator to f(x).

**Statement.**
**Theorem 17.6** If $f(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$ and $n h \rightarrow \infty, \widehat{f}(x) \xrightarrow[p]{ } f(x)$.

**Referenced equations:**

$$
    𝔼[\widehat{f}(x)]=f(x)+o(1) . \qquad (17.4)
$$

$$
    V _ {\widehat{f}}=\frac{f(x) R _ {K}}{n h}+o\left(\frac{1}{n h}\right) \qquad (17.7)
$$

**Proof.**
Theorem 17.6 follows from (17.4) and (17.7).

**Note (addendum).** Mathematical completion: Assumes i.i.d. observations $X _ 1, \dots, X _ n$ with density $f$ continuous at $x$ (or in an open neighborhood $𝒩$ of $x$), a kernel $K$ satisfying `Definition 17.1` (unit variance `Definition 17.2` is not needed), and either `Condition (17.16 bounded kernel support)`, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u) = 0$ (Parzen (1962, Theorem 2A); compare `hansen_2022_econometrics :: Theorem 19.8`). Along any deterministic sequence $h = h _ n \gt 0$ with $h _ n \to 0$ and $n h _ n \to \infty$ as $n \to \infty$, (17.4) in `Theorem 17.1` gives $\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)] = 𝔼[\widehat{f}(x)] - f(x) \to 0$, and (17.7) in `Theorem 17.2` gives $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] = \frac{f(x)R _ K}{n h _ n} + o((n h _ n)^{-1}) \to 0$; hence $𝔼[(\widehat{f}(x) - f(x))^2] = (\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)])^2 + \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] \to 0$, and Markov/Chebyshev's inequality (`Theorem 7.2` and `Theorem 7.3`) yields $ℙ(\vert\widehat{f}(x) - f(x)\vert \gt \epsilon) \le \epsilon^{-2}𝔼[(\widehat{f}(x) - f(x))^2] \to 0$ for every ${\epsilon \gt 0}$, proving $\widehat{f}(x) \xrightarrow{p} f(x)$. (For downstream applications such as bounding $\widehat{f}(x)$ away from zero in the denominator of `hansen_2022_econometrics :: Definition (19.3 Nadaraya-Watson estimator)`, pointwise consistency strengthens to *uniform* sup-norm consistency and exact rates via empirical-process VC bounds (`Theorem 18.7`): by Giné and Guillou (2002, Theorem 2.3) and Giné and Guillou (2002, Theorem 3.3)—and uniformly over shrinking bandwidth ranges $a _ n \le h \le b _ n$ by Einmahl and Mason (2005, Theorem 1) and Einmahl and Mason (2005, Corollary 1); cf. Li and Racine (2007, Theorem 1.4) on compact sets—if $f$ is bounded and uniformly continuous on $ℝ$, $K$ is compactly supported and of bounded variation on $ℝ$ (condition $(K _ 2){}$), $h _ n \downarrow 0$, $n h _ n \uparrow \infty$, $n h _ n / \log(1/h _ n) \to \infty$, $\log(1/h _ n) / \log\log n \to \infty$, and $h _ n \le c\thinspace h _ {2n}$ for some $c \gt 0$ (condition $(W _ 2){}$), then $\lim _ {n\to\infty}\sqrt{\frac{n h _ n}{2\log(1/h _ n)}}\Vert\widehat{f} - 𝔼[\widehat{f}]\Vert _ \infty = R _ K^{1/2}\Vert f\Vert _ \infty^{1/2}$ a.s., giving $\sup _ {x \in ℝ}\vert\widehat{f}(x) - f(x)\vert = O _ {\mathrm{a.s.}}\negthinspace\bigl(\sqrt{\frac{\log n}{n h _ n}} + h _ n^2\bigr)$ whenever $\Vert f''\Vert _ \infty \lt \infty$.)

**Note.** The sentence after the consistency interpretation identifies the two moment limits from which the result follows. Here script N denotes a neighborhood of x, as introduced in Section 17.4. Section 17.14 Asymptotic Distribution. Source passage: Ch_17/Ch_17.md, lines 555-555; proof lines 558-558; manuscript p. 351.

**Note (references).** (1) Einmahl, U. and Mason, D.M. (2005). "Uniform in bandwidth consistency of kernel-type function estimators." The Annals of Statistics, 33(3), 1380-1403. · [DOI 10.1214/009053605000000129](https://doi.org/10.1214/009053605000000129) (2) Giné, E. and Guillou, A. (2002). "Rates of strong uniform consistency for multivariate kernel density estimators." Annales de l'Institut Henri Poincaré (B) Probabilités et Statistiques, 38(6), 907-921. · [DOI 10.1016/S0246-0203(02)01128-7](https://doi.org/10.1016/S0246-0203(02)01128-7) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (5) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L827-L910). Also: [`theorem_17_6_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1271-L1288), [`theorem_17_6`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L26-L107)

---

### Theorem 17.7

**Depends on:** Definition (17.3 kernel density estimator), Theorem 17.1, Theorem 17.2, Condition (17.16 bounded kernel support), Theorem 9.1

**Regime.** i.i.d. observations, locally continuous second derivative, nh tending to infinity and $h=O(n^{-1/5})$, with a normalized kernel. Section 17.16 uses bounded kernel support for the formal arguments. inherited: Definition 17.2, Condition (17.16 bounded kernel support).

**Delivers.** Pointwise asymptotic normality after centering by the leading smoothing bias, with variance f(x)R_K at the √(nh) scale.

**Statement.**
**Theorem 17.7** If $f^{\prime \prime}(x)$ is continuous in $𝒩$, then as $n h \rightarrow \infty$ such that $h=O\left(n^{-1 / 5}\right)$

$$
    \sqrt{n h}\left(\widehat{f}(x)-f(x)-\frac{1}{2} f^{\prime \prime}(x) h^{2}\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, f(x) R _ {K}\right) .
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) . \qquad (17.5)
$$

**Proof.**
Define

$$
    Y _ {n i}=h^{-1 / 2}\left(K\left(\frac{X _ {i}-x}{h}\right)-𝔼\left[K\left(\frac{X _ {i}-x}{h}\right)\right]\right)
$$

so that

$$
    \sqrt{n h}(\widehat{f}(x)-𝔼[\widehat{f}(x)])=\sqrt{n} \bar{Y} _ {n} .
$$

We verify the conditions for the Lindeberg CLT (Theorem 9.1). It is necessary to verify the Lindeberg condition as Lyapunov's condition fails.

In the notation of Theorem 9.1, $\bar{\sigma} _ {n}^{2}=\mathop{\mathrm{var}}\nolimits\left[\sqrt{n} \bar{Y} _ {n}\right] \rightarrow R _ {K} f(x)$ as $h \rightarrow 0$. Notice that since the kernel function is positive and finite, $0 \leq K(u) \leq \bar{K}$, say, then $Y _ {n i}^{2} \leq h^{-1} \bar{K}^{2}$. Fix ${\epsilon\gt0}$. Then

$$
    \lim _ {n \rightarrow \infty} 𝔼\left[Y _ {n i}^{2} \mathbb{1}\left\lbrace Y _ {n i}^{2}\gt\epsilon n\right\rbrace\right] \leq \lim _ {n \rightarrow \infty} 𝔼\left[Y _ {n i}^{2} \mathbb{1}\left\lbrace\bar{K}^{2} / \epsilon\gt n h\right\rbrace\right]=0
$$

the final equality since $n h\gt\bar{K}^{2} / \epsilon$ for sufficiently large $n$. This establishes the Lindeberg condition (9.1). The Lindeberg CLT (Theorem 9.1) shows that

$$
    \sqrt{n h}(\widehat{f}(x)-𝔼[\widehat{f}(x)])=\sqrt{n} \bar{Y} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, f(x) R _ {K}\right) .
$$

Equation (17.5) established

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) .
$$

Since $h=O\left(h^{-1 / 5}\right)$

$$
    \begin{aligned}
    \sqrt{n h}\left(\widehat{f}(x)-f(x)-\frac{1}{2} f^{\prime \prime}(x) h^{2}\right) & =\sqrt{n h}(\widehat{f}(x)-𝔼[\widehat{f}(x)])+o(1) \cr
    & \xrightarrow[d]{ } \mathrm{N}\left(0, f(x) R _ {K}\right) .
    \end{aligned}
$$

This completes the proof.

**Note (printed slip).** The centered CLT display drops the index n from the row mean previously written with subscript n.

**Note (printed slip).** Near the end of the proof, the text prints $h=O(h^{-1/5})$; read $h=O(n^{-1/5})$, matching the theorem's bandwidth hypothesis.

**Note (addendum).** The proof says Lyapunov’s condition fails. At points with positive limiting variance, the proof’s uniform bound on each centered summand divided by √n tends to zero, which also implies the normalized Lyapunov condition of Section 9.2.

**Note (addendum).** Mathematical completion: Assumes i.i.d. observations $X _ 1, \dots, X _ n$ with density $f$ twice continuously differentiable on an open neighborhood $𝒩$ of $x$, a normalized second-order kernel $K$ satisfying `Definition 17.1` and `Definition 17.2`, either `Condition (17.16 bounded kernel support)`, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$, and a sequence $h = h _ n \gt 0$ with $n h _ n \to \infty$ and $h _ n = O(n^{-1/5})$ (which implies $h _ n \to 0$ and $n h _ n^5 = O(1)$; note the typo $h = O(h^{-1/5})$ near the end of the printed proof means $h = O(n^{-1/5})$, and compare Parzen (1962, Theorem 2A), Li and Racine (2007, Theorem 1.3), and companion `hansen_2022_econometrics :: Theorem 19.9`). Three mathematical points in the Section 17.16 proof require care: (1) *Positivity* $f(x) \gt 0$ *vs.* $f(x) = 0$: `Theorem 9.1` requires $\bar{\sigma} _ n^2 \gt 0$ (and studentization by $(f(x)R _ K)^{1/2}$ requires $f(x) \gt 0$). When $f(x) = 0$, `Theorem 9.1` cannot be invoked ($\bar{\sigma} _ n^2$ can vanish identically for compactly supported $K$), but `Theorem 17.2` directly gives $\mathop{\mathrm{var}}\nolimits[\sqrt{nh}(\widehat{f}(x) - 𝔼[\widehat{f}(x)])] = f(x)R _ K + o(1) = o(1)$, so `Theorem 7.2` and `Result (8.2 convergence to a constant)` yield $\sqrt{nh}(\widehat{f}(x) - 𝔼[\widehat{f}(x)]) \xrightarrow{p} 0$ (the degenerate $\mathrm{N}(0, 0)$ point mass $\delta _ 0$ under `Definition 5.5`). (2) *Exact Lindeberg threshold and why Lyapunov's condition actually holds when* $f(x) \gt 0$: Setting $X _ {n i} = Y _ {n i}$ in `Theorem 9.1` gives $\bar{\sigma} _ n^2 = n\mathop{\mathrm{var}}\nolimits[Y _ {n1}] = n(f(x)R _ K + o(1)) \gt 0$ for large $n$, so `Definition (9.2 Lindeberg's condition)` (9.1) actually reads $\frac{1}{\mathop{\mathrm{var}}\nolimits[Y _ {n1}]}𝔼\negthinspace\left[Y _ {n1}^2\mathbb{1}\lbrace Y _ {n1}^2 \gt \epsilon n\mathop{\mathrm{var}}\nolimits[Y _ {n1}]\rbrace\right] \to 0$ (the printed display omits $\mathop{\mathrm{var}}\nolimits[Y _ {n1}]$ in both places); since $0 \le K \le \bar{K}$ implies $\vert K(U) - 𝔼[K(U)]\vert \le \bar{K}$ and $Y _ {n1}^2 \le h^{-1}\bar{K}^2$, for large $n$ we have $\epsilon n\mathop{\mathrm{var}}\nolimits[Y _ {n1}] \ge \frac{1}{2}\epsilon f(x)R _ K n \gt h^{-1}\bar{K}^2$ (as $nh \to \infty$), making the indicator identically zero, so $\frac{\sqrt{n}\bar{Y} _ n}{(\mathop{\mathrm{var}}\nolimits[Y _ {n1}])^{1/2}} \xrightarrow{d} \mathrm{N}(0, 1)$ by `Theorem 9.1` and $\sqrt{n}\bar{Y} _ n \xrightarrow{d} \mathrm{N}(0, f(x)R _ K)$ by `Theorem 8.7` (Slutsky's theorem). Moreover, the proof's claim that \"Lyapunov's condition fails\" conflates the unnormalized uniform bound $\sup _ {n,i}𝔼\vert Y _ {ni}\vert^{2+\delta} \lt \infty$ of `Result (9.2 moment and variance bounds imply Lyapunov's condition)` with the actual normalized Lyapunov ratio of `Definition (9.2 Lyapunov's condition)` and Li and Racine (2007, Lemma A.5): while $𝔼\vert Y _ {n1}\vert^{2+\delta} = h^{-\delta/2}(f(x)\int _ {-\infty}^\infty K(u)^{2+\delta}\thinspace du + o(1)) \to \infty$, the normalized Lyapunov ratio equals $\frac{n𝔼\vert Y _ {n1}\vert^{2+\delta}}{(n\mathop{\mathrm{var}}\nolimits[Y _ {n1}])^{1+\delta/2}} = O((nh)^{-\delta/2}) \to 0$ for every ${\delta \gt 0}$ whenever $f(x) \gt 0$, proving the CLT directly by `Result (9.2 Lyapunov condition implies the CLT)` and Li and Racine (2007, Theorem 1.3) even for unbounded kernels! (3) *Bias remainder and optimal-rate non-central limit*: From (17.5), $\sqrt{nh}(𝔼[\widehat{f}(x)] - f(x) - \frac{1}{2}f''(x)h^2) = \sqrt{nh}\cdot o(h^2) = (nh^5)^{1/2}o(1) = o(1)$ since $n h^5 = O(1)$, so `Theorem 8.7` concludes (and when $h _ n = c n^{-1/5}$ as in (17.11), $n^{2/5}(\widehat{f}(x) - f(x)) \xrightarrow{d} \mathrm{N}\negthinspace\left(\frac{1}{2}c^2 f''(x),\thinspace c^{-1}f(x)R _ K\right){}$).

**Note.** Here script N denotes a neighborhood of x (introduced in Section 17.4), and Theorem 17.2 defines kernel roughness. Section 17.14 Asymptotic Distribution. Source passage: Ch_17/Ch_17.md, lines 562-566; proof lines 682-723; manuscript p. 351.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L934-L1174). Also: [`theorem_17_7_unnormalized`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L441-L599), [`theorem_17_7_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1290-L1310), [`theorem_17_7`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L127-L367)

---

### Definition (17.15 undersmoothing bandwidth)

**Depends on:** Definition 17.3, Definition (17.9 sample reference bandwidth rules), Definition (17.10 plug-in bandwidth)

**Statement.**
A technical way to eliminate the bias term in Theorem 17.7 is by using an **under-smoothing** bandwidth. This is a bandwidth $h$ which converges to zero faster than the optimal rate $n^{-1 / 5}$, thus $n h^{5}=o(1)$. In practice this means that $h$ is smaller than the optimal bandwidth so the estimator $\widehat{f}(x)$ is AIMSE inefficient. An undersmoothing bandwidth can be obtained by setting $h=n^{-\alpha} h _ {r}$ where $h _ {r}$ is a reference or plug-in bandwidth and ${\alpha\gt0}$.

**Note (addendum).** Mathematical completion: In the construction $h = n^{-\alpha} h _ r$ with $h _ r \asymp n^{-1/5}$, the exponent $\alpha$ must satisfy the strict two-sided bound $0 \lt \alpha \lt \frac{4}{5}$ (not merely ${\alpha \gt 0}$) whenever consistency or asymptotic normality is required (cf. `hansen_2022_econometrics :: Definition (19.14 undersmoothing bandwidth)`): since $nh \asymp n^{1 - 1/5 - \alpha} = n^{4/5 - \alpha}$, choosing $\alpha \ge \frac{4}{5}$ violates $nh \to \infty$ ($n h = O(1)$ at $\alpha = \frac{4}{5}$ and $nh \to 0$ for $\alpha \gt \frac{4}{5}$), causing $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]$ in (17.7) to fail to vanish and invalidating `Theorem 17.6` and `Theorem 17.8`.

**Note.** Section 17.15 Undersmoothing. Source passage: Ch_17/Ch_17.md, lines 578-578; manuscript p. 352.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 17.8

**Depends on:** Definition (17.15 undersmoothing bandwidth), Theorem 17.7

**Regime.** i.i.d. observations, locally continuous second derivative, nh tending to infinity and nh⁵ tending to zero, with the kernel assumptions of Theorem 17.7. inherited: Theorem 17.7.

**Delivers.** Pointwise asymptotic normality centered at f(x) with variance f(x)R_K at the √(nh) scale.

**Statement.**
**Theorem 17.8** If $f^{\prime \prime}(x)$ is continuous in $𝒩$, then as $n h \rightarrow \infty$ such that $n h^{5}=o(1)$

$$
    \sqrt{n h}(\widehat{f}(x)-f(x)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, f(x) R _ {K}\right) .
$$

**Proof.**
With a smaller bandwidth the estimator has reduced bias and increased variance. Consequently the bias is asymptotically negligible.

**Note (addendum).** Mathematical completion: Assumes i.i.d. observations $X _ 1, \dots, X _ n$ with density $f$ twice continuously differentiable in an open neighborhood $𝒩$ of $x$, a second-order kernel $K$ satisfying `Definition 17.1` (unit variance `Definition 17.2` is not needed here since any finite $\mu _ 2(K) = \int _ {-\infty}^\infty u^2 K(u)\thinspace du$ vanishes under $n h^5 = o(1){}$), and either `Condition (17.16 bounded kernel support)`, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ (cf. Li and Racine (2007, Theorem 1.3) and companion `hansen_2022_econometrics :: Theorem 19.10`). Because $n h^5 = o(1)$ is equivalent to $h = o(n^{-1/5})$ (hence $h = O(n^{-1/5})$ and $h \to 0$), `Theorem 17.7` (with unnormalized bias $\frac{1}{2}\mu _ 2(K)f''(x)h^2$ from `Definition 17.2`) gives $\sqrt{nh}\bigl(\widehat{f}(x) - f(x) - \frac{1}{2}\mu _ 2(K)f''(x)h^2\bigr) \xrightarrow{d} \mathrm{N}(0, f(x)R _ K)$, while $\bigl\vert\sqrt{nh}\cdot\frac{1}{2}\mu _ 2(K)f''(x)h^2\bigr\vert = \frac{1}{2}\mu _ 2(K)\vert f''(x)\vert(n h^5)^{1/2} \to 0$; adding this deterministic $o(1)$ term via `Theorem 8.7` (Slutsky's theorem) yields $\sqrt{nh}(\widehat{f}(x) - f(x)) \xrightarrow{d} \mathrm{N}(0, f(x)R _ K)$. When $f(x) \gt 0$, combining this limit with ratio consistency $nh\widehat{V} _ {\widehat{f}}(x) \xrightarrow{p} f(x)R _ K$ from `Definition (17.6 kernel variance estimators and standard errors)` and part 3 of `Theorem 8.7` justifies the studentized asymptotic $t$-ratio $\frac{\widehat{f}(x) - f(x)}{\widehat{V} _ {\widehat{f}}(x)^{1/2}} \xrightarrow{d} \mathrm{N}(0, 1)$ (for an alternative achieving valid centering at the IMSE-optimal rate $h \asymp n^{-1/5}$ via explicit bias estimation and studentization of the bias estimator's variance, see robust bias-corrected inference in Calonico, Cattaneo, and Farrell (2018)).

**Note.** The paragraph immediately before the theorem explains why undersmoothing makes bias negligible relative to the standard deviation. The neighborhood and kernel roughness have the meanings used in Theorem 17.7. Section 17.15 Undersmoothing. Source passage: Ch_17/Ch_17.md, lines 582-586; proof lines 580-580; manuscript p. 352.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, and Max H. Farrell (2018): “On the effect of bias estimation on coverage accuracy in nonparametric inference,” *Journal of the American Statistical Association*, 113, 767-779. · [DOI 10.1080/01621459.2017.1285776](https://doi.org/10.1080/01621459.2017.1285776) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1176-L1249). Also: [`theorem_17_8_unnormalized`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L601-L758), [`theorem_17_8_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1312-L1332), [`theorem_17_8`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L369-L439)

---

### Condition (17.16 bounded kernel support)

**Depends on:** Definition 17.1

**Regime.** The formal arguments use kernels vanishing outside a fixed bounded interval. The author states that the Gaussian case requires a more detailed argument.

**Statement.**
For simplicity all formal results assume that the kernel $K(u)$ has bounded support, that is, for some $a\lt\infty, K(u)=0$ for $\vert u\vert\gt a$. This includes most kernels used in applications with the exception of the Gaussian kernel. The results apply as well to the Gaussian kernel but with a more detailed argument.

**Note (addendum).** Mathematical completion: Across Section 17.16, bounded support $K(u) = 0$ for $\vert u\vert \gt a$ is used only to localize $x + hu \in 𝒩$ in the bias and variance expansions (17.4), (17.5), and (17.7)—the Lindeberg step in `Theorem 17.7` uses only $0 \le K(u) \le \bar{K}$, which already holds for the Gaussian kernel with $\bar{K} = (2\pi)^{-1/2}$. For unbounded kernels satisfying `Definition 17.1` and `Definition 17.2`, splitting integrals into $\lbrace\vert u\vert \le \delta/h\rbrace$ and $\lbrace\vert u\vert \gt \delta/h\rbrace$ (Parzen (1962, Theorem 1A) and Parzen (1962, Theorem 2A)) replaces compact support in every theorem of Chapter 17 whenever either $\Vert f\Vert _ \infty \lt \infty$ (controlling tail integrals by $\Vert f\Vert _ \infty \delta^{-2}\int _ {\vert u\vert \gt \delta/h} u^2 K(u)\thinspace du \to 0$ and $\Vert f\Vert _ \infty \int _ {\vert u\vert \gt \delta/h} K(u)^2\thinspace du \to 0$ via `Theorem A.26`) or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ (which holds for $K = \phi$ and controls tail integrals against arbitrary $f \in L^1(ℝ)$ via $\sup _ {\vert v - x\vert \gt \delta} h^{-3}K((v - x)/h) \le \delta^{-3}\sup _ {\vert u\vert \gt \delta/h}\vert u\vert^3 K(u) \to 0$).

**Note.** Section 17.16 Technical Proofs. Source passage: Ch_17/Ch_17.md, lines 596-596; manuscript p. 352.

**Note (references).** (1) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472)

---

[Previous part](part_02.md) · End of [`ch17`](../ch17.md)
