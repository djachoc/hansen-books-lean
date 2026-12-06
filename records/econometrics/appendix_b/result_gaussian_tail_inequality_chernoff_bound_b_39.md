[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Gaussian Tail Inequality (Chernoff Bound) B.39)

**Depends on:** Result (Markov's Inequality (standard form) B.36), hansen_2022_probabilitystatistics :: Theorem 5.3

**Regime.** standard normal scalar random variable X ~ N(0, 1); threshold t > 0

**Delivers.** Chernoff upper-tail bound P[X > t] <= exp(-t^2 / 2)

**Statement.**
**Gaussian Tail Inequality (Chernoff Bound)**. If $X \sim \mathrm{\nobreakspace N}(0,1)$, then for any $t\gt0$,

$$
    ℙ[X\gt t] \leq \exp \left(-\frac{t^{2}}{2}\right) . \qquad (\text{B.39})
$$

**Referenced equations:**

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

**Proof.**
**Proof of Gaussian Tail Inequality (B.39)**. Since $t\gt0$, using Markov's inequality (B.36), and the moment generating function of the standard normal (See *Probability and Statistics for Economists*, Theorem 5.3)

$$
    ℙ[X\gt t]=ℙ\left[\exp (t X)\gt\exp \left(t^{2}\right)\right] \leq \frac{𝔼[\exp (t X)]}{\exp \left(t^{2}\right)}=\frac{\exp \left(\frac{t^{2}}{2}\right)}{\exp \left(t^{2}\right)}
$$

which simplies to (B.39).

**Note (addendum).** Mathematical completion: Assume $X \sim \mathrm{N}(0, 1)$ and $t \gt 0$ (at $t = 0$, $ℙ[X \gt 0] = 1/2 \le 1 = \exp(0)$ also holds; Boucheron, Lugosi, and Massart (2013, Section 2.2)). In the printed proof, the set equality $\lbrace X \gt t\rbrace = \lbrace\exp(\lambda X) \gt \exp(\lambda t)\rbrace$ holds for every ${\lambda \gt 0}$ by strict monotonicity of $\exp$, and the Gaussian moment generating function identity $𝔼[\exp(\lambda X)] = \exp(\lambda^{2}/2)$ (`hansen_2022_probabilitystatistics :: Theorem 5.3`) follows directly by completing the square: $(2\pi)^{-1/2}\int _ {-\infty}^{\infty} e^{\lambda x - x^{2}/2}\thinspace dx = e^{\lambda^{2}/2}(2\pi)^{-1/2}\int _ {-\infty}^{\infty} e^{-(x - \lambda)^{2}/2}\thinspace dx = e^{\lambda^{2}/2}$. Minimizing the Chernoff bound $e^{-\lambda t}𝔼[e^{\lambda X}] = \exp(-\lambda t + \lambda^{2}/2)$ over ${\lambda \gt 0}$ attains its unique minimum at $\lambda = t \gt 0$, yielding (B.39), and symmetry $-X \sim \mathrm{N}(0, 1)$ together with `Result (Boole's Inequality (Union Bound) B.24)` gives the two-sided bound $ℙ[\vert X\vert \gt t] \le 2\exp(-t^{2}/2)$ for all $t \ge 0$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 253-257; proof lines 568-574; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L233-L260)
