[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.2

**Depends on:** Theorem 9.1, Result (9.2 moment and variance bounds imply Lyapunov's condition), Result (9.2 Lyapunov condition implies the CLT)

**Regime.** Independent, possibly heterogeneous observations with a uniform moment of order 2 + delta and average variance converging to a finite limit, possibly zero.

**Delivers.** Convergence in distribution of the centered sample mean scaled by the square root of n to a normal variable with the limiting average variance.

**Statement.**
**Theorem 9.2** Suppose $X _ {n i}$ are independent but not necessarily identically distributed and (9.3) and (9.5) hold. Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\bar{X} _ {n}-𝔼\left[\bar{X} _ {n}\right]\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) .
$$

**Referenced equations:**

$$
    \sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}\lt\infty . \qquad (9.3)
$$

$$
    \frac{\bar{\sigma} _ {n}^{2}}{n}=n^{-1} \sum _ {i=1}^{n} \sigma _ {n i}^{2} \rightarrow \sigma^{2}\lt\infty . \qquad (9.5)
$$

$$
    \liminf _ {n \rightarrow \infty} \frac{\bar{\sigma} _ {n}^{2}}{n}\gt0 . \qquad (9.4)
$$

**Proof.**
Without loss of generality suppose $𝔼\left[X _ {n i}\right]=0$.

First, suppose that $\sigma^{2}=0$. Then $\mathop{\mathrm{var}}\nolimits\left[\sqrt{n} \bar{X} _ {n}\right]=\bar{\sigma} _ {n}^{2} \rightarrow \sigma^{2}=0$ so $\sqrt{n} \bar{X} _ {n} \xrightarrow[p]{ } 0$ and hence $\sqrt{n} \bar{X} _ {n} \xrightarrow[d]{ } 0$. The random variable $\mathrm{N}\left(0, \sigma^{2}\right)=\mathrm{N}(0,0)$ is 0 with probability 1, so this is $\sqrt{n} \bar{X} _ {n} \xrightarrow[d]{ } \mathrm{N}\left(0, \sigma^{2}\right)$ as stated.

Now suppose that $\sigma^{2}\gt0$. This implies (9.4). Together with (9.3) this implies Lyapunov's condition, and hence Lindeberg's condition, and hence Theorem 9.1, which states $\bar{\sigma} _ {n}^{-1 / 2} \sqrt{n} \bar{X} _ {n} \xrightarrow[d]{ } \mathrm{N}(0,1)$. Combined with (9.5) we deduce $\sqrt{n} \bar{X} _ {n} \xrightarrow[d]{ } \mathrm{N}\left(0, \sigma^{2}\right)$ as stated.

**Note (printed slip).** The zero-variance case prints $\bar\sigma _ n^2$ for the variance of $\sqrt n\thinspace\bar X _ n$. With the variance sum defined in Section 9.2, this is $\bar\sigma _ n^2/n$.

**Note (printed slip).** The positive-variance case prints $\bar\sigma _ n^{-1/2}\sqrt n\thinspace\bar X _ n$. The standardization in Theorem 9.1 is $n\bar X _ n/\bar\sigma _ n$.

**Note (addendum).** Mathematical completion (printed variance-notation fixes and complete proof): Assume for each $n \ge 1$ that $X _ {n1}, \dots, X _ {nn}$ are mutually independent real random variables with $\sigma _ {ni}^{2} = \mathop{\mathrm{var}}\nolimits[X _ {ni}]$, $\bar{\sigma} _ {n}^{2} = \sum _ {i=1}^{n} \sigma _ {ni}^{2}$ (as in Theorem 9.1 and (9.5)), $\bar{X} _ {n} = n^{-1}\sum _ {i=1}^{n} X _ {ni}$, and $\sigma^{2} \in [0, \infty)$ (automatically nonnegative since $\sigma _ {ni}^{2} \ge 0$; cf. `hansen_2022_econometrics :: Theorem 6.5`). Note two notation slips in the printed proof on p. 188: line 472 writes $\mathop{\mathrm{var}}\nolimits[\sqrt{n}\bar{X} _ {n}] = \bar{\sigma} _ {n}^{2}$ instead of $n^{-1}\bar{\sigma} _ {n}^{2}$, and line 474 writes $\bar{\sigma} _ {n}^{-1/2}\sqrt{n}\bar{X} _ {n}$ (conflating $\bar{\sigma} _ {n}^{2}$ with the average variance $v _ {n}^{2} := n^{-1}\bar{\sigma} _ {n}^{2}$ and taking a fourth root) instead of $(\sum _ {i=1}^{n} X _ {ni})/\bar{\sigma} _ {n} = v _ {n}^{-1}\sqrt{n}\bar{X} _ {n}$. *Complete proof*: Condition (9.3) ensures $𝔼\vert X _ {ni}\vert \lt \infty$ and $\sigma _ {ni}^{2} \lt \infty$ (Theorem 2.11), and centering $Y _ {n i} := X _ {n i} - 𝔼[X _ {n i}]$ preserves (9.3) up to $2^{2+\delta}$ by Theorem 4.16, with $W _ {n} := \sqrt{n}(\bar{X} _ {n} - 𝔼[\bar{X} _ {n}]) = n^{-1/2}\sum _ {i=1}^{n} Y _ {ni}$ satisfying $𝔼[W _ {n}] = 0$ and $\mathop{\mathrm{var}}\nolimits[W _ {n}] = v _ {n}^{2} = n^{-1}\bar{\sigma} _ {n}^{2} \to \sigma^{2}$ by independence (Theorem 4.8 and Theorem 4.10). If $\sigma^{2} = 0$, Chebyshev's inequality (Theorem 7.1, or Theorem 7.2) gives $ℙ[\vert W _ {n}\vert \gt \epsilon] \le \epsilon^{-2}v _ {n}^{2} \to 0$ for every ${\epsilon \gt 0}$, so $W _ {n} \xrightarrow{p} 0$ and `Result (8.2 convergence to a constant)` yields $W _ {n} \xrightarrow{d} 0 \sim \mathrm{N}(0, 0) = \delta _ {0}$. If $\sigma^{2} \gt 0$, (9.5) implies $\liminf _ {n \to \infty} n^{-1}\bar{\sigma} _ {n}^{2} = \sigma^{2} \gt 0$ (which is (9.4), with $\bar{\sigma} _ {n}^{2} \gt 0$ for all $n \ge N$), so `Result (9.2 moment and variance bounds imply Lyapunov's condition)`, `Result (9.2 Lyapunov condition implies the CLT)`, and Theorem 9.1 give $Z _ {n} := (\sum _ {i=1}^{n} Y _ {ni})/\bar{\sigma} _ {n} = W _ {n}/v _ {n} \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$; since $v _ {n} = \sqrt{\bar{\sigma} _ {n}^{2}/n} \to \sigma$, part 2 of Theorem 8.7 (Slutsky's Theorem) yields $W _ {n} = v _ {n}Z _ {n} \xrightarrow{d} \sigma Z \sim \mathrm{N}(0, \sigma^{2})$.

**Note.** Section 9.2 Heterogeneous Central Limit Theory. Source passage: Ch_09/Ch_09.md, lines 85-89; proof lines 470-474; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L788-L997)
