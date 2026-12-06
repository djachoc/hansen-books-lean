[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Result (9.5 uniform square integrability and the Lindeberg condition)

**Depends on:** Definition (9.5 uniform square integrability), Definition (9.2 Lindeberg's condition)

**Regime.** Uniform square integrability of the array entries and a variance scale bounded below by a positive constant, with the normalization as printed.

**Delivers.** Claimed implication from uniform square integrability to the Lindeberg condition.

**Statement.**
Uniform square integrability is similar (but slightly stronger) to the Lindeberg condition (9.1) when $\bar{\sigma} _ {n}^{2} \geq \delta\gt0$.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\vert Z _ {n}\right\vert^{2} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert^{2}\gt M\right\rbrace\right]=0 . \qquad (9.9)
$$

**Proof.**
To see this, assume (9.9) holds for $Z _ {n}=X _ {n i}$. Then for any ${\epsilon\gt0}$ there is an $M$ large enough so that $\limsup _ {n \rightarrow \infty} 𝔼\left[Z _ {n}^{2} \mathbb{1}\left\lbrace Z _ {n}^{2}\gt M\right\rbrace\right] \leq \epsilon \delta$. Since $\epsilon n \bar{\sigma} _ {n}^{2} \rightarrow \infty$, we have

$$
    \frac{1}{n \bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{n} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon n \bar{\sigma} _ {n}^{2}\right\rbrace\right] \leq \frac{\epsilon \delta}{\bar{\sigma} _ {n}^{2}} \leq \epsilon
$$

which implies (9.1).

**Note (addendum).** The display writes $n\bar{\sigma} _ n^2$ where (9.1) has $\bar{\sigma} _ n^2 = \sum _ {i=1}^n \sigma _ {ni}^2$, implicitly treating $\bar{\sigma} _ n^2$ as the average variance $n^{-1}\sum _ {i=1}^n \sigma _ {ni}^2$. With $\bar{\sigma} _ n^2$ defined as the row sum in Theorem 9.1, the implication requires the average-variance lower bound $n^{-1}\bar{\sigma} _ n^2 \geq \delta \gt 0$ of (9.4) (with uniform square integrability uniformly across $1 \leq i \leq n$); under $\bar{\sigma} _ n^2 \geq \delta \gt 0$ alone, $X _ {n1} \in \lbrace-1,1\rbrace$ and $X _ {n2}=\dots=X _ {nn}=0$ has uniformly integrable squares yet fails (9.1).

**Note (addendum).** Mathematical completion (average-variance notation fix, array proof, and counterexample to converse): Notice that lines 194-199 switch $\bar{\sigma} _ {n}^{2}$ from the variance *sum* $\sum _ {i=1}^{n} \sigma _ {ni}^{2}$ of (9.1) to the *average* variance $n^{-1}\sum _ {i=1}^{n} \sigma _ {ni}^{2}$ (so the row variance sum in line 198 is written $n\bar{\sigma} _ {n}^{2}$ with $\bar{\sigma} _ {n}^{2} \ge \delta \gt 0$). Keeping Theorem 9.1's notation $\bar{\sigma} _ {n}^{2} = \sum _ {i=1}^{r _ {n}} \sigma _ {ni}^{2}$ for a centered array $\lbrace X _ {ni} : 1 \le i \le r _ {n}\rbrace$ with $r _ {n} \to \infty$ and $\liminf _ {n \to \infty} r _ {n}^{-1}\bar{\sigma} _ {n}^{2} \ge 2\delta \gt 0$ (or centering uncentered $X _ {n i}$ via `Definition (9.5 uniform square integrability)`), assume array-uniform square integrability $\lim _ {M \to \infty} \limsup _ {n \to \infty} \max _ {1 \le i \le r _ {n}} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \gt M\rbrace] = 0$ (Davidson (1994, Theorem 23.10) and Davidson (1994, Theorem 23.18); cf. `hansen_2022_econometrics :: Theorem 6.4` and `hansen_2022_econometrics :: Theorem 10.10`): given ${\epsilon, \eta \gt 0}$, choose $M \gt 0$ and $N _ {1}$ so $\max _ {1 \le i \le r _ {n}} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \gt M\rbrace] \le \eta\delta$ for $n \ge N _ {1}$, and choose $N _ {2} \ge N _ {1}$ so $r _ {n}^{-1}\bar{\sigma} _ {n}^{2} \ge \delta$ and $\epsilon\bar{\sigma} _ {n}^{2} \gt M$ for $n \ge N _ {2}$; then $\bar{\sigma} _ {n}^{-2}\sum _ {i=1}^{r _ {n}} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \ge \epsilon\bar{\sigma} _ {n}^{2}\rbrace] \le \bar{\sigma} _ {n}^{-2}r _ {n}(\eta\delta) \le \eta$ for all $n \ge N _ {2}$, proving (9.1). To see why uniform square integrability is strictly stronger than (9.1) even when $n^{-1}\bar{\sigma} _ {n}^{2} \to 1$, take independent $X _ {n1} \in \lbrace-n^{1/4}, n^{1/4}\rbrace$ with probability ${1}/2$ each and $X _ {n2}, \dots, X _ {nn} \in \lbrace-1, 1\rbrace$ with probability ${1}/2$ each: then $n^{-1}\bar{\sigma} _ {n}^{2} = (\sqrt{n} + n - 1)/n \to 1$ and for $n \gt \max(\epsilon^{-2}, \epsilon^{-1})$ the Lindeberg sum in (9.1) is identically ${0}$, yet $\max _ {1 \le i \le n} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \gt M\rbrace] = \sqrt{n} \to \infty$ for every $M \gt 0$.

**Note.** The estimate at the top of folio 183 follows the comparison sentence. Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 194-194; proof lines 195-201; manuscript p. 183.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L817-L875). Also: [`result_9_5_uniform_square_integrability_rowLength`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2175-L2253), [`result_9_5_uniform_square_integrability_ennreal`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L736-L815)
