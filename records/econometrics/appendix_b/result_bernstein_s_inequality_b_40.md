[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Bernstein's Inequality B.40)

**Depends on:** Result (Markov's Inequality (standard form) B.36)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; &#124;X_i&#124; <= M < infty; bar{sigma}^2 = sum\_{i=1}^n E[X_i^2]; threshold epsilon > 0

**Delivers.** exponential tail bound for sums of bounded independent mean-zero random variables

**Statement.**
**Bernstein's Inequality**. If $X _ {i} \in ℝ$ are independent, $𝔼\left[X _ {i}\right]=0, \bar{\sigma}^{2}=\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right]$, and $\left\vert X _ {i}\right\vert \leq M\lt\infty$, then for all ${\epsilon\gt0}$,

$$
    ℙ\left[\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert\gt\epsilon\right] \leq 2 \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.40})
$$

**Referenced equations:**

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.**
**Proof of Bernsteins's Inequality (B.40)**. We first show

$$
    ℙ\left[\sum _ {i=1}^{n} X _ {i}\gt\epsilon\right] \leq \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.54})
$$

Set $\sigma _ {i}^{2}=𝔼\left[X _ {i}^{2}\right]$ and $t=\epsilon /\left(2 \bar{\sigma}^{2}+2 M \epsilon\right)\gt0$. Observe that

$$
    t^{k} \leq \frac{\epsilon}{2 \bar{\sigma}^{2}}\left(\frac{1}{2 M}\right)^{k-2} t \qquad (\text{B.55})
$$

and $\left\vert X _ {i}\right\vert \leq M$ implies

$$
    𝔼\left[X _ {i}^{k}\right] \leq \sigma _ {i}^{2}(2 M)^{k-2} . \qquad (\text{B.56})
$$

Using Markov's inequality (B.36) the left side of (B.54) equals

$$
    ℙ\left[\exp \left(t \sum _ {i=1}^{n} X _ {i}\right)\gt\exp (t \epsilon)\right] \leq e^{-t \epsilon} 𝔼\left[\exp \left(t \sum _ {i=1}^{n _ {i}} X _ {i}\right)\right]=e^{-t \epsilon} \prod _ {i=1}^{n} 𝔼\left[\exp \left(t X _ {i}\right)\right] . \qquad (\text{B.57})
$$

Expanding the exponential function, using the assumption $𝔼\left[X _ {i}\right]=0$, (B.55), and (B.56)

$$
    \begin{aligned}
    𝔼\left[\exp \left(t X _ {i}\right)\right] & =1+t 𝔼\left[x _ {i}\right]+\sum _ {k=2}^{\infty} \frac{t^{k} 𝔼\left[X _ {i}^{k}\right]}{k!} \cr
    & \leq 1+\frac{\sigma _ {i}^{2} \epsilon t}{2 \bar{\sigma}^{2}} \sum _ {k=2}^{\infty} \frac{1}{k!} \cr
    & \leq 1+\frac{\sigma _ {i}^{2} \epsilon t}{2 \bar{\sigma}^{2}} \cr
    & \leq \exp \left(\frac{\sigma _ {i}^{2} \epsilon t}{2 \bar{\sigma}^{2}}\right) .
    \end{aligned}
$$

This means that the right side of (B.57) is less than

$$
    \exp \left(-t \epsilon+\frac{\epsilon t}{2}\right)=\exp \left(-\frac{\epsilon t}{2}\right)=\exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon / 3}\right)
$$

the second equality using the defintion $t=\epsilon /\left(2 \bar{\sigma}^{2}+2 M \epsilon\right)$. This establishes (B.54).

Replacing $X _ {i}$ with $-X _ {i}$ in the above argument we obtain

$$
    ℙ\left[\sum _ {i=1}^{n} X _ {i}\lt-\epsilon\right] \leq \exp \left(-\frac{\epsilon^{2}}{4 \bar{\sigma}^{2}+4 M \epsilon}\right) . \qquad (\text{B.58})
$$

Together, (B.54) and (B.58) establish (B.40).

**Note (printed slip).** In the proof, display (B.57) prints upper summation limit $n _ i$ for $n$ in the middle term, the next display prints lowercase $𝔼[x _ i]$ for $𝔼[X _ i]$, and the unnumbered display following it prints $4M\epsilon/3$ for $4M\epsilon$ in the denominator when substituting $t = \epsilon/(2\bar{\sigma}^2 + 2M\epsilon)$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $X _ {1}, \dots, X _ {n}$ are *mutually* independent (pairwise independence does not suffice for $𝔼[\prod _ {i=1}^{n} e^{tX _ {i}}] = \prod _ {i=1}^{n} 𝔼[e^{tX _ {i}}]$) Borel-measurable real random variables with $𝔼[X _ {i}] = 0$ and $\vert X _ {i}\vert \le M$ $ℙ$-a.s. for all $i = 1, \dots, n$, and assume $M \gt 0$ (if $M = 0$, then $X _ {i} = 0$ $ℙ$-a.s. and $\bar{\sigma}^{2} = 0$, so $ℙ[\vert\sum _ {i=1}^{n} X _ {i}\vert \gt \epsilon] = 0$ for ${\epsilon \gt 0}$ while the denominator $4\bar{\sigma}^{2} + 4M\epsilon = 0$ divides by zero; similarly, inside the proof, if $\bar{\sigma}^{2} = 0$ with $M \gt 0$ then $X _ {i} = 0$ $ℙ$-a.s. and $0 \le 2\exp(-\epsilon/(4M))$ holds directly without dividing by $\bar{\sigma}^{2}$ in (B.55)). When $\bar{\sigma}^{2} \gt 0$ and $M \gt 0$: in (B.55), $t = \frac{\epsilon}{2\bar{\sigma}^{2} + 2M\epsilon} \gt 0$ satisfies both $t \le \frac{\epsilon}{2\bar{\sigma}^{2}}$ and $t \le \frac{1}{2M}$, so for every $k \ge 2$, $t^{k} = t \cdot t \cdot t^{k-2} \le \frac{\epsilon}{2\bar{\sigma}^{2}}(2M)^{-(k-2)}t$; in (B.56), $\vert X _ {i}\vert \le M$ $ℙ$-a.s. implies $\vert 𝔼[X _ {i}^{k}]\vert \le 𝔼[X _ {i}^{2}\vert X _ {i}\vert^{k-2}] \le \sigma _ {i}^{2}M^{k-2} \le \sigma _ {i}^{2}(2M)^{k-2}$; and in the Taylor expansion of $𝔼[\exp(tX _ {i})]$, interchanging $𝔼$ and $\sum _ {k=0}^{\infty}$ is justified by dominated convergence since $\sum _ {k=0}^{N} \frac{t^{k}\vert X _ {i}\vert^{k}}{k!} \le e^{tM} \lt \infty$ $ℙ$-a.s., with $\sum _ {k=2}^{\infty} \frac{1}{k!} = e - 2 \lt 1$ and $1 + u \le e^{u}$. Note that retaining $M^{k-2}$ and $\sum _ {k=2}^{\infty} \frac{(tM)^{k-2}}{k!} \le \frac{1}{2(1 - tM/3)}$ yields the classical sharper Bernstein bound $ℙ[\vert\sum _ {i=1}^{n} X _ {i}\vert \gt \epsilon] \le 2\exp(-\frac{\epsilon^{2}}{2\bar{\sigma}^{2} + 2M\epsilon/3})$ (Boucheron, Lugosi, and Massart (2013, Corollary 2.11); van der Vaart and Wellner (1996, Lemma 2.2.10); Billingsley (1999, Theorem M20)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 259-263; proof lines 576-625; manuscript p. 983.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L479-L532)
