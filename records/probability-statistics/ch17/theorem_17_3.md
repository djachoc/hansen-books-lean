[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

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
