[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Billingsley's Inequality B.52)

**Depends on:** Result (Chebyshev's Inequality B.38)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; partial sums S_i = sum\_{j=1}^i X_j; sigma_n^2 = var[S_n]; threshold lambda > 2 sqrt(2)

**Delivers.** Lévy-Ottaviani-Billingsley maximal tail inequality P[max\_{1 <= i <= n} &#124;S_i&#124; > sigma_n lambda] <= 2 P[&#124;S_n&#124; > sigma_n lambda / 2]

**Statement.**
**Billingsley's Inequality**. If $X _ {i}$ are independent, $𝔼\left[X _ {i}\right]=0, S _ {i}=\sum _ {j=1}^{i} X _ {j}$, and $\sigma _ {n}^{2}=\mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]$, then for any $\lambda\gt2 \sqrt{2}$,

$$
    ℙ\left[\max _ {1 \leq i \leq n}\left\vert S _ {i}\right\vert\gt\sigma _ {n} \lambda\right] \leq 2 ℙ\left[\left\vert S _ {n}\right\vert\gt\frac{\sigma _ {n} \lambda}{2}\right] . \qquad (\text{B.52})
$$

Billingsley (1968, Lemma 10.7).

**Referenced equations:**

$$
    ℙ[\vert X-𝔼[X]\vert\gt\epsilon] \leq \epsilon^{-2} \mathop{\mathrm{var}}\nolimits[X] . \qquad (\text{B.38})
$$

**Proof.**
**Proof of Billingsley's Inequality (B.52)**. Without loss of generality assume $\sigma _ {n}^{2}=1$. Define the events

$$
    A _ {i}=\left\lbrace\left\vert S _ {i}\right\vert\gt\lambda, \max _ {j\lt i}\left\vert S _ {j}\right\vert \leq \lambda\right\rbrace .
$$

These events are disjoint. Their union is

$$
    A=\bigcup _ {i=1}^{n} A _ {i}=\left\lbrace\max _ {i \leq n}\left\vert S _ {i}\right\vert\gt\lambda\right\rbrace .
$$

Then

$$
    ℙ[A]=ℙ\left[\bigcup _ {i=1}^{n} A _ {i}\right] \leq ℙ\left[\left\vert S _ {n}\right\vert\gt\frac{\lambda}{2}\right]+ℙ\left[\left\lbrace\bigcup _ {i=1}^{n} A _ {i}\right\rbrace \cap\left\lbrace\left\vert S _ {n}\right\vert \leq \frac{\lambda}{2}\right\rbrace\right] .
$$

Since the $A _ {i}$ are disjoint the second term on the right equals

$$
    \sum _ {i=1}^{n} ℙ\left[A _ {i} \cap\left\lbrace\left\vert S _ {n}\right\vert \leq \frac{\lambda}{2}\right\rbrace\right] \leq \sum _ {i=1}^{n} ℙ\left[A _ {i} \cap\left\lbrace\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right\rbrace\right],
$$

the inequality because the events $\left\lbrace\left\vert S _ {i}\right\vert\gt\lambda\right\rbrace$ and $\left\lbrace\left\vert S _ {n}\right\vert \leq \frac{\lambda}{2}\right\rbrace$ imply $\left\lbrace\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right\rbrace$. The events $A _ {i}$ and $\left\lbrace\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right\rbrace$ independent (because $X _ {i}$ are independent) so final term equals

$$
    \sum _ {i=1}^{n} ℙ\left[A _ {i}\right] ℙ\left[\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right] \leq \sum _ {i=1}^{n} ℙ\left[A _ {i}\right] \frac{4}{\lambda^{2}} \mathop{\mathrm{var}}\nolimits\left[S _ {n}-S _ {i}\right] \leq \sum _ {i=1}^{n} ℙ\left[A _ {i}\right] \frac{4}{\lambda^{2}} \leq \frac{ℙ[A]}{2} .
$$

The first inequality is Chebyshev's, the second is $\mathop{\mathrm{var}}\nolimits\left[S _ {n}-S _ {i}\right] \leq \sigma _ {n}^{2}=1$, the final is $4 / \lambda^{2}\lt1 / 2$ when $\lambda \gt 2 \sqrt{2}$. We have shown that $ℙ[A] \leq ℙ\left[\left\vert S _ {n}\right\vert\gt\lambda / 2\right]+ℙ[A] / 2$, which upon rearrangement is (B.52).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $\lambda \gt 2\sqrt{2}$, and $X _ {1}, \dots, X _ {n}$ are *mutually* independent Borel-measurable real random variables with $𝔼[X _ {i}^{2}] \lt \infty$ and $𝔼[X _ {i}] = 0$ for all $i = 1, \dots, n$ (so $\sigma _ {n}^{2} = \sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[X _ {i}] = 𝔼[S _ {n}^{2}] \lt \infty$; cf. Billingsley (1995, Theorem 22.5) and Etemadi's moment-free counterpart $ℙ[\max _ {i \le n}\vert S _ {i}\vert \ge 3\alpha] \le 3\max _ {i \le n}ℙ[\vert S _ {i}\vert \ge \alpha]$ in Billingsley (1999, Theorem M19)). In the printed proof, normalizing to $\sigma _ {n}^{2} = 1$ via $X _ {i}/\sigma _ {n}$ requires $\sigma _ {n} \gt 0$: if $\sigma _ {n} = 0$, then $\mathop{\mathrm{var}}\nolimits[X _ {i}] = 0$ and $𝔼[X _ {i}] = 0$ imply $X _ {i} = 0$ $ℙ$-a.s. for every $i$, so $S _ {i} = 0$ $ℙ$-a.s. and for $\lambda \gt 2\sqrt{2} \gt 0$ both sides of (B.52) read $ℙ[0 \gt 0] = 0$, holding trivially. When $\sigma _ {n} = 1$: on $A _ {i} \cap \lbrace\vert S _ {n}\vert \le \lambda/2\rbrace$ we have $\vert S _ {i}\vert \gt \lambda$ and $\vert S _ {n}\vert \le \lambda/2$, so the reverse triangle inequality gives $\vert S _ {n} - S _ {i}\vert \ge \vert S _ {i}\vert - \vert S _ {n}\vert \gt \lambda - \lambda/2 = \lambda/2$; mutual independence ensures $A _ {i} \in \sigma(X _ {1}, \dots, X _ {i}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \sigma(X _ {i+1}, \dots, X _ {n}) \ni \lbrace\vert S _ {n} - S _ {i}\vert \gt \lambda/2\rbrace$ (trivial at $i = n$ where $ℙ[\vert0\vert \gt \lambda/2] = 0$); and rearranging $ℙ[A] \le ℙ[\vert S _ {n}\vert \gt \lambda/2] + (4/\lambda^{2})ℙ[A]$ actually holds for all ${\lambda \gt 2}$ with factor $(1 - 4/\lambda^{2})^{-1}$, which is ${\lt 2}$ when $\lambda \gt 2\sqrt{2}$ ($4/\lambda^{2} \lt 1/2$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 350-356; proof lines 1054-1084; manuscript p. 985.

**Note (references).** (1) Billingsley, Patrick (1968): *Convergence of Probability Measures*, Wiley. · [ISBN 0-471-07242-7](https://openlibrary.org/books/OL5615634M) (2) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (3) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L5165-L5211). Also: [`result_billingsley_s_inequality_b_fin`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L5213-L5286)
