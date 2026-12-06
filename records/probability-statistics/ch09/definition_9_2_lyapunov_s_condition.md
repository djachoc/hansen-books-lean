[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Definition (9.2 Lyapunov's condition)

**Depends on:** none

**Statement.**
All of the following assume $r _ {n}=n$.

One such alternative is called **Lyapunov's condition**: For some ${\delta\gt0}$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2+\delta}} \sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}=0 . \qquad (9.2)
$$

**Note (addendum).** Mathematical completion: Requires ${\delta \gt 0}$ strictly (at $\delta = 0$, the ratio equals $\bar{\sigma} _ {n}^{-2}\sum _ {i=1}^{n} \sigma _ {ni}^{2} = 1 \not\to 0$), $𝔼\vert X _ {ni}\vert^{2+\delta} \lt \infty$ for all $1 \le i \le r _ {n}$ (so $\sigma _ {ni}^{2} \lt \infty$ by Theorem 2.11), and $\bar{\sigma} _ {n}^{2} = \sum _ {i=1}^{r _ {n}} \sigma _ {ni}^{2} \gt 0$ for all sufficiently large $n$, extending verbatim to general row lengths $r _ {n}$ (cf. `hansen_2022_econometrics :: Theorem 6.5`). When $\mu _ {ni} = 𝔼[X _ {ni}] \ne 0$ (as permitted in Theorem 9.2), (9.2) must be stated on the centered variables $L _ {n, 2+\delta} := \bar{\sigma} _ {n}^{-(2+\delta)}\sum _ {i=1}^{r _ {n}} 𝔼\vert X _ {ni} - \mu _ {ni}\vert^{2+\delta} \to 0$: for $X _ {ni} = n + \varepsilon _ {ni}$ with $\varepsilon _ {ni} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $\bar{\sigma} _ {n} = \sqrt{n}$ and the centered ratio vanishes at rate $n^{-\delta/2}$, whereas the uncentered ratio in (9.2) diverges at rate $n^{2+\delta/2}$. By Bobkov, Chistyakov, and Götze (2023, Proposition 4.2.1), $\delta \mapsto L _ {n, 2+\delta}^{1/\delta}$ is nondecreasing on $(0, \infty)$ (so (9.2) at $\delta _ {2} \gt \delta _ {1} \gt 0$ implies (9.2) at $\delta _ {1}$), while Bobkov, Chistyakov, and Götze (2023, Proposition 4.2.2) gives $L _ {n, 2+\delta} \ge r _ {n}^{-\delta/2}$ via Hölder's inequality (Theorem 4.15), forcing $r _ {n} \to \infty$; moreover, (9.2) is strictly stronger than (9.1), as i.i.d. symmetric $X _ {i}$ with density $c\vert x\vert^{-3}(\log\vert x\vert)^{-2}\mathbb{1}\lbrace\vert x\vert \ge e\rbrace$ have finite positive variance (satisfying (9.1)) yet $𝔼\vert X _ {i}\vert^{2+\delta} = \infty$ for all ${\delta \gt 0}$.

**Note.** The normalizing scale is the square root of the sum of the variances in the row, as defined in Theorem 9.1. Section 9.2 Heterogeneous Central Limit Theory. Source passage: Ch_09/Ch_09.md, lines 33-33, 35-39; manuscript p. 179-180.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
