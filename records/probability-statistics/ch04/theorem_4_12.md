[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.12

**Depends on:** Definition 4.12, Definition 4.13, Theorem 4.11, Theorem 2.10

**Regime.** Two random variables with finite variances.

**Delivers.** Bounds on the absolute covariance and absolute correlation.

**Statement.**
**Theorem 4.12 Covariance Inequality**. For any random variables $X$ and $Y$ with finite variances

$$
    \begin{aligned}
    \vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert & \leq(\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y]])^{1 / 2} \cr
    \vert\mathop{\mathrm{corr}}\nolimits(X, Y)\vert & \leq 1 .
    \end{aligned}
$$

**Proof.**
We apply the Expectation (Theorem 2.10) and Cauchy-Schwarz (Theorem 4.11) inequalities to find

$$
    \vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert \leq 𝔼\vert(X-𝔼[X])(Y-𝔼[Y])\vert \leq(\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y])^{1 / 2}
$$

as stated.

**Note (addendum).** Mathematical completion: The covariance bound $\vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert \le \sqrt{\mathop{\mathrm{var}}\nolimits[X]\mathop{\mathrm{var}}\nolimits[Y]}$ holds for all $X, Y \in L^{2}(ℙ)$ ($𝔼[X^{2}] \lt \infty$ and $𝔼[Y^{2}] \lt \infty$, using `Theorem 2.10` for $\vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert = \vert 𝔼[(X - \mu _ {X})(Y - \mu _ {Y})]\vert \le 𝔼\vert(X - \mu _ {X})(Y - \mu _ {Y})\vert$ together with `Theorem 4.11`; cf. Davidson (1994, Theorem 9.20) and `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`), whereas the correlation bound $\vert\mathop{\mathrm{corr}}\nolimits(X, Y)\vert \le 1$ additionally requires non-degeneracy $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$ (`Definition 4.13`), under which dividing by $\sqrt{\mathop{\mathrm{var}}\nolimits[X]\mathop{\mathrm{var}}\nolimits[Y]} \gt 0$ completes the proof. By the signed equality characterization in `Theorem 4.11` applied to $X - \mu _ {X}$ and $Y - \mu _ {Y}$, when $0 \lt \mathop{\mathrm{var}}\nolimits[X], \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, equality $\vert\mathop{\mathrm{corr}}\nolimits(X, Y)\vert = 1$ holds if and only if $Y - \mu _ {Y} = b(X - \mu _ {X})$, i.e., $Y = a + b X$ $ℙ$-almost surely for deterministic constants $a = \mu _ {Y} - b\mu _ {X} \in ℝ$ and $b \ne 0$, with $\mathop{\mathrm{corr}}\nolimits(X, Y) = +1 \iff b \gt 0$ and $\mathop{\mathrm{corr}}\nolimits(X, Y) = -1 \iff b \lt 0$.

**Note.** Section 4.13 Cauchy-Schwarz. Source passage: Ch_04/Ch_04.md, lines 762-769; proof lines 771-777; manuscript p. 94.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L248-L265)
