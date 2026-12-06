[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Exponential Inequality B.43)

**Depends on:** Definition (B.4 Rademacher random variable)

**Regime.** independent Rademacher random variables varepsilon_1, ..., varepsilon_n; arbitrary real constants a_1, ..., a_n

**Delivers.** sub-Gaussian moment generating function bound E[exp(sum\_{i=1}^n a_i varepsilon_i)] <= exp((sum\_{i=1}^n a_i^2) / 2)

**Statement.**
**Exponential Inequality**. If $\varepsilon _ {i}$ are independent Rademacher random variables, then for any constants $a _ {i}$,

$$
    𝔼\left[\exp \left(\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right)\right] \leq \exp \left(\frac{\sum _ {i=1}^{n} a _ {i}^{2}}{2}\right) . \qquad (\text{B.43})
$$

**Proof.**
**Proof of Exponential Inequality (B.43)**. Using the definition of the exponential function and the fact $(2 k)!\geq 2^{k} k!$,

$$
    \begin{aligned}
    \frac{\exp (-u)+\exp (u)}{2} & =\frac{1}{2} \sum _ {k=0}^{\infty} \frac{1}{k!}\left((-u)^{k}+u^{k}\right) \cr
    & =\sum _ {k=0}^{\infty} \frac{u^{2 k}}{(2 k)!} \cr
    & \leq \sum _ {k=0}^{\infty} \frac{\left(u^{2} / 2\right)^{k}}{k!} \cr
    & =\exp \left(\frac{u^{2}}{2}\right) . \qquad (\text{B.66})
    \end{aligned}
$$

Taking expectations and applying (B.66),

$$
    \exp \left(a _ {i} \varepsilon _ {i}\right)=\frac{\exp \left(-a _ {i}\right)+\exp \left(-a _ {i}\right)}{2} \leq \exp \left(\frac{\lambda^{2} a _ {i}^{2}}{2}\right) . \qquad (\text{B.67})
$$

Since the $\varepsilon _ {i}$ are independent and applying (B.67),

$$
    𝔼\left[\exp \left(\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right)\right]=\prod _ {i=1}^{n} 𝔼\left[\exp \left(a _ {i} \varepsilon _ {i}\right)\right] \leq \prod _ {i=1}^{n} \exp \left(\frac{\lambda^{2} a _ {i}^{2}}{2}\right)=\exp \left(\frac{\lambda^{2} \sum _ {i=1}^{n} a _ {i}^{2}}{2}\right) . \qquad (\text{B.68})
$$

This is (B.43).

**Note (printed slip).** Display (B.67) omits $𝔼[\cdot]$ on the left-hand side, prints $\exp(-a _ i) + \exp(-a _ i)$ for $\exp(-a _ i) + \exp(a _ i)$ in the numerator, and inserts an extraneous factor $\lambda^2$ on the right-hand side (carried into (B.68)); read $𝔼[\exp(a _ i\varepsilon _ i)] = (\exp(-a _ i) + \exp(a _ i))/2 \leq \exp(a _ i^2/2)$ and omit $\lambda^2$ in (B.68).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, real constants $a _ {1}, \dots, a _ {n} \in ℝ$, and *mutually* independent Rademacher random variables $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ (complementing the printed slips in (B.67)–(B.68)). In the proof of $\cosh(a) = \sum _ {k=0}^{\infty} \frac{a^{2k}}{(2k)!} \le \sum _ {k=0}^{\infty} \frac{(a^{2}/2)^{k}}{k!} = \exp(a^{2}/2)$, the factorial inequality $(2k)! \ge 2^{k}k!$ holds for every integer $k \ge 0$ (equality at $k = 0, 1$) because $(2k)! = \prod _ {j=1}^{k} (2j)(2j - 1) = 2^{k}k!\prod _ {j=1}^{k} (2j - 1) \ge 2^{k}k!$, and mutual independence of $(\varepsilon _ {1}, \dots, \varepsilon _ {n})$ justifies $𝔼[\prod _ {i=1}^{n} \exp(a _ {i}\varepsilon _ {i})] = \prod _ {i=1}^{n} 𝔼[\exp(a _ {i}\varepsilon _ {i})]$ (`hansen_2022_probabilitystatistics :: Theorem 4.5`). Combining (B.43) applied to $\lambda a _ {i}$ (${\lambda \gt 0}$) with Chernoff's bound gives Hoeffding's Rademacher tail bound $ℙ[\vert\sum _ {i=1}^{n} a _ {i}\varepsilon _ {i}\vert \gt t] \le 2\exp(-t^{2}/(2\sum _ {i=1}^{n} a _ {i}^{2}))$ for all $t \gt 0$ ($\sum _ {i=1}^{n} a _ {i}^{2} \gt 0$), and Hoeffding's lemma extends (B.43) to any mutually independent centered random variables $X _ {i} \in [c _ {i}, d _ {i}]$ as $𝔼[\exp(\sum _ {i=1}^{n} X _ {i})] \le \exp(\frac{1}{8}\sum _ {i=1}^{n} (d _ {i} - c _ {i})^{2})$ (Boucheron, Lugosi, and Massart (2013, Lemma 2.2) and Boucheron, Lugosi, and Massart (2013, Theorem 2.8); van der Vaart and Wellner (1996, Lemma 2.2.8)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 286-290; proof lines 714-737; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1144-L1173)
