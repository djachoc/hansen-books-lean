[Probability and Statistics: records](../README.md) / [`ch09`](../ch09.md) / part 1 of 4

### Theorem 9.1

**Depends on:** Definition (9.2 Lindeberg's condition)

**Regime.** Row-wise independent, centered triangular array with finite variances, positive row variance sum and Lindeberg’s condition for every positive threshold.

**Delivers.** Convergence in distribution of the standardized row sum to N(0,1).

**Statement.**
**Theorem 9.1 Lindeberg Central Limit Theorem**. Suppose for each $n, X _ {n i}, i=1, \ldots, r _ {n}$ are independent but not necessarily identically distributed with expectations $𝔼\left[X _ {n i}\right]=0$ and variances $\sigma _ {n i}^{2}=𝔼\left[X _ {n i}^{2}\right]$. Suppose $\bar{\sigma} _ {n}^{2}=\sum _ {i=1}^{r _ {n}} \sigma _ {n i}^{2}\gt0$ and for all ${\epsilon\gt0}$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

Then as $n \rightarrow \infty$

$$
    \frac{\sum _ {i=1}^{r _ {n}} X _ {n i}}{\bar{\sigma} _ {n}} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) .
$$

**Proof.** Not proved in source. The book says: "The proof of the Lindeberg CLT is advanced so we do not present it here. See Billingsley (1995, Theorem 27.2)."

**Note (addendum).** Mathematical completion (omitted characteristic-function and Stein proofs of Theorem 9.1): Assume for each $n \ge 1$ that $r _ {n} \ge 1$ and $X _ {n1}, \dots, X _ {nr _ {n}}$ are mutually independent real random variables on $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ with $𝔼[X _ {n i}] = 0$, $\sigma _ {ni}^{2} = 𝔼[X _ {ni}^{2}] \lt \infty$, and $\bar{\sigma} _ {n}^{2} = \sum _ {i=1}^{r _ {n}} \sigma _ {ni}^{2} \in (0, \infty)$ (at least for all $n \ge N _ {0}$). Set $Y _ {ni} := X _ {ni}/\bar{\sigma} _ {n}$, $s _ {ni}^{2} := 𝔼[Y _ {ni}^{2}] = \sigma _ {ni}^{2}/\bar{\sigma} _ {n}^{2}$ (so $\sum _ {i=1}^{r _ {n}} s _ {ni}^{2} = 1$), $Z _ {n} := \sum _ {i=1}^{r _ {n}} Y _ {ni}$, and $L _ {n}(\epsilon) := \sum _ {i=1}^{r _ {n}} 𝔼[Y _ {ni}^{2}\mathbb{1}\lbrace Y _ {ni}^{2} \ge \epsilon\rbrace] \to 0$ for every ${\epsilon \gt 0}$. *Proof* (Davidson (1994, Theorem 23.6), Davidson (1994, Lemma 23.7), and Davidson (1994, Lemma 23.8); Billingsley (1995, Theorem 27.2); cf. `hansen_2022_econometrics :: Theorem 6.4`): (1) *Uniform variance and max-summand negligibility*: For any ${\epsilon \gt 0}$ and $1 \le i \le r _ {n}$, $s _ {ni}^{2} = 𝔼[Y _ {ni}^{2}\mathbb{1}\lbrace Y _ {ni}^{2} \lt \epsilon\rbrace] + 𝔼[Y _ {ni}^{2}\mathbb{1}\lbrace Y _ {ni}^{2} \ge \epsilon\rbrace] \le \epsilon + L _ {n}(\epsilon)$, so $\eta _ {n} := \max _ {1 \le i \le r _ {n}} s _ {ni}^{2} \to 0$ (which forces $r _ {n} \ge \eta _ {n}^{-1} \to \infty$, and gives $ℙ[\max _ {1 \le i \le r _ {n}} Y _ {ni}^{2} \ge \epsilon] \le \epsilon^{-1}L _ {n}(\epsilon) \to 0$ by Davidson (1994, Theorem 23.16)). (2) *Remainder bounds without complex logarithms*: For all $u \in ℝ$, integrating $e^{iu} - 1 - iu = -\int _ {0}^{u} (u - s)e^{is}\thinspace ds$ gives $\vert e^{iu} - (1 + iu - u^{2}/2)\vert = \vert\int _ {0}^{u} (u - s)(1 - e^{is})\thinspace ds\vert \le \min(\vert u\vert^{3}/6, u^{2})$ using $\vert1 - e^{is}\vert \le \min(\vert s\vert, 2)$, and for all $x \ge 0$, Taylor's Theorem (Theorem A.16) gives $0 \le e^{-x} - (1 - x) \le x^{2}/2$. Also, telescoping $\prod _ {i=1}^{m} a _ {i} - \prod _ {i=1}^{m} b _ {i} = \sum _ {i=1}^{m} (\prod _ {j\lt i} a _ {j})(a _ {i} - b _ {i})(\prod _ {k\gt i} b _ {k})$ yields $\vert\prod _ {i=1}^{m} a _ {i} - \prod _ {i=1}^{m} b _ {i}\vert \le \sum _ {i=1}^{m} \vert a _ {i} - b _ {i}\vert$ for any $a _ {i}, b _ {i} \in ℂ$ with $\vert a _ {i}\vert, \vert b _ {i}\vert \le 1$ (Davidson (1994, Lemma 23.7)). (3) *Characteristic-function limit*: Fix $t \in ℝ$ and set $\varphi _ {ni}(t) := 𝔼[e^{itY _ {ni}}]$ (Definition 2.22). For $n$ large enough that $t^{2}\eta _ {n} \le 2$, every factor satisfies $\vert\varphi _ {ni}(t)\vert \le 1$, $\vert1 - t^{2}s _ {ni}^{2}/2\vert \le 1$, and $e^{-t^{2}s _ {ni}^{2}/2} \le 1$. Since $𝔼[Y _ {n i}] = 0$, splitting on $\lbrace Y _ {ni}^{2} \lt \epsilon\rbrace$ and $\lbrace Y _ {ni}^{2} \ge \epsilon\rbrace$ yields $\sum _ {i=1}^{r _ {n}} \vert\varphi _ {ni}(t) - (1 - t^{2}s _ {ni}^{2}/2)\vert \le \sum _ {i=1}^{r _ {n}} 𝔼[\min(\vert tY _ {ni}\vert^{3}/6, t^{2}Y _ {ni}^{2})] \le \frac{\vert t\vert^{3}\sqrt{\epsilon}}{6}\sum _ {i=1}^{r _ {n}} s _ {ni}^{2} + t^{2}L _ {n}(\epsilon) = \frac{\vert t\vert^{3}\sqrt{\epsilon}}{6} + t^{2}L _ {n}(\epsilon)$, so taking $\limsup _ {n \to \infty}$ and letting ${\epsilon \downarrow 0}$ gives $\sum _ {i=1}^{r _ {n}} \vert\varphi _ {ni}(t) - (1 - t^{2}s _ {ni}^{2}/2)\vert \to 0$. Meanwhile, $\sum _ {i=1}^{r _ {n}} \vert e^{-t^{2}s _ {ni}^{2}/2} - (1 - t^{2}s _ {ni}^{2}/2)\vert \le \frac{t^{4}}{8}\sum _ {i=1}^{r _ {n}} s _ {ni}^{4} \le \frac{t^{4}}{8}\eta _ {n}\sum _ {i=1}^{r _ {n}} s _ {ni}^{2} = \frac{t^{4}}{8}\eta _ {n} \to 0$. By row-wise mutual independence (Theorem 4.5 iterated across $1 \le i \le r _ {n}$), $\vert 𝔼[e^{itZ _ {n}}] - e^{-t^{2}/2}\vert = \vert\prod _ {i=1}^{r _ {n}} \varphi _ {ni}(t) - \prod _ {i=1}^{r _ {n}} e^{-t^{2}s _ {ni}^{2}/2}\vert \to 0$, and the characteristic-function form of Lévy's Continuity Theorem (van der Vaart (1998, Theorem 2.13); Theorem 8.1 as printed concerns moment generating functions) yields $Z _ {n} \xrightarrow{d} \mathrm{N}(0, 1)$. Moreover, Stein's method delivers the non-asymptotic Kolmogorov rate $\sup _ {z \in ℝ} \vert ℙ[Z _ {n} \le z] - \Phi(z)\vert \le 4(\sum _ {i=1}^{r _ {n}} 𝔼[Y _ {ni}^{2}\mathbb{1}\lbrace\vert Y _ {ni}\vert \gt 1\rbrace] + \sum _ {i=1}^{r _ {n}} 𝔼[\vert Y _ {ni}\vert^{3}\mathbb{1}\lbrace\vert Y _ {ni}\vert \le 1\rbrace])^{1/2}$ of Chen, Goldstein, and Shao (2011, Theorem 3.2) and Chen, Goldstein, and Shao (2011, Theorem 3.3), whose right-hand side is at most $4(L _ {n}(1) + \sqrt{\epsilon} + L _ {n}(\epsilon))^{1/2} \to 4\epsilon^{1/4}$ for every $\epsilon \in (0, 1]$, providing a direct Fourier-free proof as well.

**Note.** Section 9.2 Heterogeneous Central Limit Theory. Source passage: Ch_09/Ch_09.md, lines 15-25; manuscript p. 179.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L248-L350). Also: [`theorem_9_1`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L352-L376)

---

### Definition (9.2 Lindeberg's condition)

**Depends on:** none

**Statement.**
The key assumption is equation (9.1) which is known as **Lindeberg's Condition**. In its raw form it is difficult to interpret. The intuition for (9.1) is that it excludes any single observation from dominating the asymptotic distribution. Since (9.1) is quite abstract, in many contexts we use more elementary conditions which are simpler to interpret.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (9.1) requires $\sigma _ {ni}^{2} = \mathop{\mathrm{var}}\nolimits[X _ {ni}] \lt \infty$ for all $1 \le i \le r _ {n}$ and $\bar{\sigma} _ {n}^{2} = \sum _ {i=1}^{r _ {n}} \sigma _ {ni}^{2} \gt 0$ for all sufficiently large $n$; when $\mu _ {ni} = 𝔼[X _ {ni}] \ne 0$, $X _ {n i}$ in (9.1) is replaced by $X _ {ni} - \mu _ {ni}$ (cf. `hansen_2022_econometrics :: Theorem 6.4`). Quantifying over all ${\epsilon \gt 0}$ makes strict/weak and linear/quadratic thresholds equivalent ($\lbrace Y^{2} \gt \epsilon\bar{\sigma} _ {n}^{2}\rbrace \subseteq \lbrace Y^{2} \ge \epsilon\bar{\sigma} _ {n}^{2}\rbrace \subseteq \lbrace Y^{2} \gt (\epsilon/2)\bar{\sigma} _ {n}^{2}\rbrace$, and monotonicity in $\epsilon$ reduces verification to $\epsilon _ {m} = 1/m \downarrow 0$). Mathematically, 'excludes any single observation from dominating' is Feller's asymptotic negligibility condition $\max _ {1 \le i \le r _ {n}} ℙ[\vert X _ {ni} - \mu _ {ni}\vert \gt \epsilon\bar{\sigma} _ {n}] \to 0$ (${\forall \epsilon \gt 0}$, or $\max _ {1 \le i \le r _ {n}} \sigma _ {ni}^{2}/\bar{\sigma} _ {n}^{2} \to 0$): by Feller's necessity theorem (Davidson (1994, Theorem 23.13); Billingsley (1995, Theorem 27.2)), for row-wise independent centered arrays, $Z _ {n} \xrightarrow{d} \mathrm{N}(0, 1)$ together with asymptotic negligibility is both necessary and sufficient for (9.1), quantified non-asymptotically by the Hall-Barbour bound $(1 - e^{-\epsilon^{2}/4})\bar{\sigma} _ {n}^{-2}\sum _ {i=1}^{r _ {n}} 𝔼[(X _ {ni} - \mu _ {ni})^{2}\mathbb{1}\lbrace\vert X _ {ni} - \mu _ {ni}\vert \gt \epsilon\bar{\sigma} _ {n}\rbrace] \le 43(\sup _ {z \in ℝ} \vert ℙ[Z _ {n} \le z] - \Phi(z)\vert + \bar{\sigma} _ {n}^{-4}\sum _ {i=1}^{r _ {n}} \sigma _ {ni}^{4})$ of Chen, Goldstein, and Shao (2011, Theorem 3.8). Without asymptotic negligibility, (9.1) can fail even when $Z _ {n} \sim \mathrm{N}(0, 1)$ identically: in Davidson (1994, Example 23.14), independent $X _ {i} \sim \mathrm{N}(0, 2^{i})$ with $r _ {n} = n$ yield $Z _ {n} \sim \mathrm{N}(0, 1)$ for every $n$, yet $\sigma _ {nn}^{2}/\bar{\sigma} _ {n}^{2} = 2^{n}/(2^{n+1} - 2) \to 1/2 \gt 0$ so (9.1) fails.

**Note.** The variance symbol in (9.1) denotes the sum of the variances in a row of independent centered variables, as defined in Theorem 9.1. Section 9.2 Heterogeneous Central Limit Theory. Source passage: Ch_09/Ch_09.md, lines 32-32; manuscript p. 179.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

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

---

### Result (9.2 Lyapunov condition implies the CLT)

**Depends on:** Definition (9.2 Lyapunov's condition), Definition (9.2 Lindeberg's condition), Theorem 9.1

**Regime.** Independent centered rows of length n with positive total variance and the Lyapunov moment condition for some positive delta.

**Delivers.** Lindeberg’s condition and the scalar normal limit.

**Statement.**
Lyapunov's condition implies Lindeberg's condition and hence the CLT.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2+\delta}} \sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}=0 . \qquad (9.2)
$$

**Proof.**
Indeed, the left-side of (9.1) is bounded by

$$
    \begin{aligned}
    & \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{n} 𝔼\left[\frac{\left\vert X _ {n i}\right\vert^{2+\delta}}{\left\vert X _ {n i}\right\vert^{\delta}} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right] \cr
    & \leq \lim _ {n \rightarrow \infty} \frac{1}{\epsilon^{\delta / 2} \bar{\sigma} _ {n}^{2+\delta}} \sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta} \cr
    & =0
    \end{aligned}
$$

by (9.2).

**Note (addendum).** Mathematical completion (division-free proof and quantitative Berry-Esseen rate): Assume for each $n$ that $X _ {n1}, \dots, X _ {nr _ {n}}$ are mutually independent with $𝔼[X _ {n i}] = 0$ (or replace $X _ {n i}$ by $X _ {ni} - \mu _ {ni}$), $𝔼\vert X _ {ni}\vert^{2+\delta} \lt \infty$ for fixed ${\delta \gt 0}$, and $\bar{\sigma} _ {n}^{2} = \sum _ {i=1}^{r _ {n}} 𝔼[X _ {ni}^{2}] \gt 0$ for all sufficiently large $n$ (valid for general $r _ {n}$, not only $r _ {n} = n$; cf. Davidson (1994, Theorem 23.11) and `hansen_2022_econometrics :: Theorem 6.5`). To avoid dividing by $\vert X _ {ni}\vert^{\delta}$ on $\lbrace X _ {ni} = 0\rbrace$ and writing $\lim _ {n \to \infty}$ on the Lindeberg ratio before its convergence is proved, fix ${\epsilon \gt 0}$: on $\lbrace X _ {ni}^{2} \ge \epsilon\bar{\sigma} _ {n}^{2}\rbrace$ strict monotonicity of $u \mapsto u^{\delta/2}$ gives $\vert X _ {ni}\vert^{\delta} \ge \epsilon^{\delta/2}\bar{\sigma} _ {n}^{\delta} \gt 0$, yielding the everywhere pointwise bound $0 \le X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \ge \epsilon\bar{\sigma} _ {n}^{2}\rbrace \le \epsilon^{-\delta/2}\bar{\sigma} _ {n}^{-\delta}\vert X _ {ni}\vert^{2+\delta}\mathbb{1}\lbrace X _ {ni}^{2} \ge \epsilon\bar{\sigma} _ {n}^{2}\rbrace \le \epsilon^{-\delta/2}\bar{\sigma} _ {n}^{-\delta}\vert X _ {ni}\vert^{2+\delta}$. Taking expectations and summing over $i = 1, \dots, r _ {n}$ gives $0 \le \bar{\sigma} _ {n}^{-2}\sum _ {i=1}^{r _ {n}} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \ge \epsilon\bar{\sigma} _ {n}^{2}\rbrace] \le \epsilon^{-\delta/2}\bar{\sigma} _ {n}^{-(2+\delta)}\sum _ {i=1}^{r _ {n}} 𝔼\vert X _ {ni}\vert^{2+\delta} \to 0$ by (9.2), so (9.1) holds by squeezing and Theorem 9.1 yields $Z _ {n} := \bar{\sigma} _ {n}^{-1}\sum _ {i=1}^{r _ {n}} X _ {ni} \xrightarrow{d} \mathrm{N}(0, 1)$. Even stronger, when $\delta \in (0, 1]$, Chen and Shao (2004, Theorem 2.4) (and Chen, Goldstein, and Shao (2011, Theorem 3.6) with constant ${9.4}$ at $\delta = 1$, or Bobkov, Chistyakov, and Götze (2023, Proposition 4.4.1)) delivers the explicit non-asymptotic Katz-Petrov / Berry-Esseen rate $\sup _ {x \in ℝ} \vert ℙ[Z _ {n} \le x] - \Phi(x)\vert \le 75\thinspace\bar{\sigma} _ {n}^{-(2+\delta)}\sum _ {i=1}^{r _ {n}} 𝔼\vert X _ {ni}\vert^{2+\delta}$.

**Note.** The estimate immediately following the claim bounds the Lindeberg expression by the Lyapunov expression. Section 9.2 Heterogeneous Central Limit Theory. Source passage: Ch_09/Ch_09.md, lines 41-41; proof lines 42-52; manuscript p. 180.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Chen, L. H. Y. and Q.-M. Shao (2004), "Normal Approximation Under Local Dependence," The Annals of Probability 32(3A), 1985-2028. · [DOI 10.1214/009117904000000450](https://doi.org/10.1214/009117904000000450) (3) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (4) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (5) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L484-L512). Also: [`result_9_2_lyapunov_condition_implies_clt_eventually`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L378-L482)

---

### Result (9.2 moment and variance bounds imply Lyapunov's condition)

**Depends on:** Definition (9.2 Lyapunov's condition), Result (9.2 Lyapunov condition implies the CLT)

**Regime.** Independent rows of length n with a uniform moment of order 2 + delta and a strictly positive lower limit for average variance.

**Delivers.** Lyapunov’s condition and the heterogeneous central limit theorem.

**Statement.**
Lyapunov's condition is still awkward to interpret. A still simpler condition is a uniform moment bound: For some ${\delta\gt0}$

$$
    \sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}\lt\infty . \qquad (9.3)
$$

This is typically combined with the lower variance bound

$$
    \liminf _ {n \rightarrow \infty} \frac{\bar{\sigma} _ {n}^{2}}{n}\gt0 . \qquad (9.4)
$$

These bounds together imply Lyapunov's condition.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2+\delta}} \sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}=0 . \qquad (9.2)
$$

**Proof.**
To see this, (9.3) and (9.4) imply there is some $C\lt\infty$ such that $\sup _ {n, i} 𝔼\left[\left\vert X _ {n i}\right\vert^{2+\delta}\right] \leq C$ and $\liminf _ {n \rightarrow \infty} n^{-1} \bar{\sigma} _ {n}^{2} \geq C^{-1}$. Without loss of generality assume $\mu _ {n i}=0$. Then the left side of (9.2) is bounded by

$$
    \lim _ {n \rightarrow \infty} \frac{C^{2+\delta / 2}}{n^{\delta / 2}}=0 .
$$

Lyapunov's condition holds and hence the CLT.

**Note (addendum).** Mathematical completion: Two steps in the printed proof require justification (cf. Davidson (1994, Theorem 23.12)): (1) *Centering preserves (9.3)*: Because (9.3) bounds uncentered moments $\sup _ {n,i} 𝔼\vert X _ {ni}\vert^{2+\delta} =: B \lt \infty$, one cannot assume $\mu _ {ni} := 𝔼[X _ {ni}] = 0$ without checking that $Y _ {ni} := X _ {ni} - \mu _ {ni}$ still satisfies a uniform $(2 + \delta)$-moment bound. By Minkowski's inequality (Theorem 4.16) and Lyapunov's inequality (Theorem 2.11), $(𝔼\vert Y _ {ni}\vert^{2+\delta})^{1/(2+\delta)} \le (𝔼\vert X _ {ni}\vert^{2+\delta})^{1/(2+\delta)} + \vert\mu _ {ni}\vert \le 2(𝔼\vert X _ {ni}\vert^{2+\delta})^{1/(2+\delta)} \le 2B^{1/(2+\delta)}$, so $\sup _ {n,i} 𝔼\vert Y _ {ni}\vert^{2+\delta} \le 2^{2+\delta}B \lt \infty$, while $\mathop{\mathrm{var}}\nolimits[Y _ {ni}] = \mathop{\mathrm{var}}\nolimits[X _ {ni}] = \sigma _ {ni}^{2}$ (Theorem 2.7). (2) *Finite-*$n$ *variance bound and squeeze*: Letting $\eta := \frac{1}{2}\liminf _ {n \to \infty} n^{-1}\bar{\sigma} _ {n}^{2} \gt 0$ from (9.4), there exists $N \in ℕ$ such that $n^{-1}\bar{\sigma} _ {n}^{2} \ge \eta \gt 0$ (hence $\bar{\sigma} _ {n}^{2} \ge n\eta \gt 0$) for all $n \ge N$. Setting $C := \max(2^{2+\delta}B, \eta^{-1}, 1)$, for every $n \ge N$ we have $0 \le \bar{\sigma} _ {n}^{-(2+\delta)}\sum _ {i=1}^{n} 𝔼\vert Y _ {ni}\vert^{2+\delta} \le (nC^{-1})^{-(1+\delta/2)}(nC) = C^{2+\delta/2}n^{-\delta/2} \to 0$ as $n \to \infty$ (for general row lengths $r _ {n}$, the same bound gives $C^{2+\delta/2}r _ {n}^{-\delta/2} \to 0$ provided $r _ {n} \to \infty$ and $\liminf _ {n \to \infty} r _ {n}^{-1}\bar{\sigma} _ {n}^{2} \gt 0$).

**Note.** The paragraph after the claim bounds the normalized moment sum by a constant times a negative power of n. Section 9.2 Heterogeneous Central Limit Theory. Source passage: Ch_09/Ch_09.md, lines 54-66; proof lines 67-73; manuscript p. 180.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L514-L595). Also: [`result_9_2_moment_variance_bounds_imply_rowLength`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L597-L736)

---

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

---

### Theorem 9.3

**Depends on:** Theorem 9.1, Definition (9.11 matrix square root), Theorem 4.19, Theorem 8.4

**Regime.** Independent centered vectors within each row with positive minimum eigenvalue of the row covariance sum and the norm-tail condition (9.6).

**Delivers.** Convergence in distribution of the covariance-normalized vector sum to the standard multivariate normal.

**Statement.**
**Theorem 9.3 Multivariate Lindeberg CLT**. Suppose that for all $n, X _ {n i} \in ℝ^{k}, i=1, \ldots, r _ {n}$, are independent but not necessarily identically distributed with expectation $𝔼\left[X _ {n i}\right]=0$ and covariance matrices $\Sigma _ {n i}=𝔼\left[X _ {n i} X _ {n i}^{\prime}\right]$. Set $\bar{\Sigma} _ {n}=\sum _ {i=1}^{n} \Sigma _ {n i}$ and $\nu _ {n}^{2}=\lambda _ {\text {min }}\left(\bar{\Sigma} _ {n}\right)$. Suppose $\nu _ {n}^{2}\gt0$ and for all ${\epsilon\gt0}$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert X _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert X _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.6)
$$

Then as $n \rightarrow \infty$

$$
    \bar{\Sigma} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} X _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right) .
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

**Proof.**
Set $\lambda \in ℝ^{k}$ with with $\lambda^{\prime} \lambda=1$ and define $U _ {n i}=\lambda _ {n}^{\prime} \bar{\Sigma}^{-1 / 2} X _ {n i}$.
The matrix $𝑨^{1 / 2}$ is called a matrix square root of $𝑨$ and is defined as a solution to $𝑨^{1 / 2} 𝑨^{1 / 2 \prime}=𝑨$.
Notice that $U _ {n i}$ are independent and has variance $\sigma _ {n i}^{2}=\lambda^{\prime} \bar{\Sigma} _ {n}^{-1 / 2} \Sigma _ {n i} \bar{\Sigma} _ {n}^{-1 / 2} \lambda$ and $\bar{\sigma} _ {n}^{2}=\sum _ {i=1}^{r _ {n}} \sigma _ {n i}^{2}=1$. It is sufficient to verify (9.1). By the Schwarz inequality (Theorem 4.19),

$$
    \begin{aligned}
    U _ {n i}^{2} & =\left(\lambda^{\prime} \bar{\Sigma} _ {n}^{-1 / 2} X _ {n i}\right)^{2} \cr
    & \leq \lambda^{\prime} \bar{\Sigma} _ {n}^{-1} \lambda\left\Vert X _ {n i}\right\Vert^{2} \cr
    & \leq \frac{\left\Vert X _ {n i}\right\Vert^{2}}{\lambda _ {\min }\left(\bar{\Sigma} _ {n}\right)} \cr
    & =\frac{\left\Vert X _ {n i}\right\Vert^{2}}{\nu _ {n}^{2}} .
    \end{aligned}
$$

Then

$$
    \begin{aligned}
    \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[U _ {n i}^{2} \mathbb{1}\left\lbrace U _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right] & =\sum _ {i=1}^{r _ {n}} 𝔼\left[U _ {n i}^{2} \mathbb{1}\left\lbrace U _ {n i}^{2} \geq \epsilon\right\rbrace\right] \cr
    & \leq \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert X _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert X _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right] \cr
    & \rightarrow 0
    \end{aligned}
$$

by (9.6). This establishes (9.1). We deduce from Theorem 9.1 that

$$
    \sum _ {i=1}^{r _ {n}} u _ {n i}=\lambda^{\prime} \bar{\Sigma} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} X _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1)=\lambda^{\prime} Z
$$

where $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)$. Since this holds for all $\lambda$, the conditions of Theorem 8.4 are satisfied and we deduce that

$$
    \bar{\Sigma} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} X _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)
$$

as stated.

**Note (printed slip).** The statement prints $\bar{\Sigma} _ n = \sum _ {i=1}^n \Sigma _ {ni}$, although the row has $r _ n$ summands and (9.6), the conclusion, and the proof all sum to $r _ n$; read $\bar{\Sigma} _ n = \sum _ {i=1}^{r _ n} \Sigma _ {ni}$.

**Note (printed slip).** In the proof, the definition of $U _ {n i}$ prints $U _ {ni} = \lambda _ n' \bar{\Sigma}^{-1/2} X _ {ni}$ (putting the subscript $n$ on $\lambda$ instead of $\bar{\Sigma}$); read $U _ {ni} = \lambda' \bar{\Sigma} _ n^{-1/2} X _ {ni}$ as used throughout the rest of the proof.

**Note (printed slip).** The projected sum uses lowercase $u _ {n i}$ for the variable defined as $U _ {n i}$.

**Note (addendum).** Mathematical completion (printed slips, non-symmetric square-root counterexample, and factor-invariant proof): Assume $𝔼\Vert X _ {ni}\Vert^{2} \lt \infty$ for all $1 \le i \le r _ {n}$ so each $\Sigma _ {ni}$ and $\bar{\Sigma} _ {n} := \sum _ {i=1}^{r _ {n}} \Sigma _ {ni}$ are finite symmetric positive semidefinite matrices (Theorem 4.21; note the statement prints upper summation index $n$ instead of $r _ {n}$ in $\bar{\Sigma} _ {n}$), with $\nu _ {n}^{2} = \lambda _ {\min}(\bar{\Sigma} _ {n}) \gt 0$ ensuring $\bar{\Sigma} _ {n} \gt 0$ (cf. Davidson (1994, Theorem 25.5) and Davidson (1994, Theorem 25.6), and `hansen_2022_econometrics :: Theorem 6.4`, whose Mahalanobis quadratic form $X _ {ni}'\bar{\Sigma} _ {n}^{-1}X _ {ni} \le \Vert X _ {ni}\Vert^{2}/\nu _ {n}^{2}$ is implied by (9.6)). In the printed proof (lines 476-505), note three minor typos ($\lambda _ {n}'\bar{\Sigma}^{-1/2}$ for $\lambda'\bar{\Sigma} _ {n}^{-1/2}$, missing transpose on $(\bar{\Sigma} _ {n}^{-1/2})'$ in $\sigma _ {ni}^{2}$, and lowercase $u _ {n i}$ for $U _ {n i}$ in line 502; restricting to $\lambda'\lambda = 1$ is exactly what Theorem 8.4 requires), plus a genuine matrix-algebra subtlety: `Definition (9.11 matrix square root)` requires only $𝑩𝑩' = \bar{\Sigma} _ {n}$ without symmetry of $𝑩 := \bar{\Sigma} _ {n}^{1/2}$, under which $\sigma _ {ni}^{2} = \mathop{\mathrm{var}}\nolimits[U _ {ni}] = \lambda'𝑩^{-1}\Sigma _ {ni}(𝑩^{-1})'\lambda$ (Theorem 4.22, summing to $\lambda'𝑩^{-1}\bar{\Sigma} _ {n}(𝑩^{-1})'\lambda = \lambda'\lambda = 1$), whereas line 483's inequality $(\lambda'𝑩^{-1}X _ {ni})^{2} \le (\lambda'\bar{\Sigma} _ {n}^{-1}\lambda)\Vert X _ {ni}\Vert^{2}$ *fails* for non-symmetric square roots: for the Cholesky factor $𝑩 = \binom{1\nobreakspace0}{2\nobreakspace1}$ of $\bar{\Sigma} _ {n} = \binom{1\nobreakspace2}{2\nobreakspace5}$ (Horn and Johnson (2012, Corollary 7.2.9)), $\lambda = (0, 1)'$, and $X _ {n i} = (-2, 1)'$, $U _ {ni}^{2} = 25 \gt 5 = (\lambda'\bar{\Sigma} _ {n}^{-1}\lambda)\Vert X _ {ni}\Vert^{2}$. Choosing the unique symmetric positive definite square root (Horn and Johnson (2012, Theorem 7.2.6)) restores $(𝑩^{-1})' = 𝑩^{-1}$ and $(𝑩^{-1})^{2} = \bar{\Sigma} _ {n}^{-1}$; more generally, for *every* factor $𝑩𝑩' = \bar{\Sigma} _ {n}$, the Schwarz inequality (Theorem 4.19) gives $U _ {ni}^{2} = (((𝑩^{-1})'\lambda)'X _ {ni})^{2} \le \lambda'(𝑩'𝑩)^{-1}\lambda\thinspace\Vert X _ {ni}\Vert^{2} \le \lambda _ {\max}((𝑩'𝑩)^{-1})\Vert X _ {ni}\Vert^{2} = \Vert X _ {ni}\Vert^{2}/\nu _ {n}^{2}$ because $𝑩'𝑩 = 𝑩^{-1}(𝑩𝑩')𝑩$ is similar to $\bar{\Sigma} _ {n}$ and shares its spectrum. From $0 \le U _ {ni}^{2} \le \Vert X _ {ni}\Vert^{2}/\nu _ {n}^{2}$, $\lbrace U _ {ni}^{2} \ge \epsilon\rbrace \subseteq \lbrace\Vert X _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$, giving $U _ {ni}^{2}\mathbb{1}\lbrace U _ {ni}^{2} \ge \epsilon\rbrace \le \nu _ {n}^{-2}\Vert X _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert X _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$; hence Theorem 9.1 gives $\sum _ {i=1}^{r _ {n}} U _ {ni} \xrightarrow{d} \mathrm{N}(0, 1)$ for $\Vert\lambda\Vert = 1$, rescaling by $\Vert\lambda\Vert$ (and $0 \xrightarrow{d} 0$ at $\lambda = 0$) gives $\lambda'\bar{\Sigma} _ {n}^{-1/2}\sum _ {i=1}^{r _ {n}} X _ {ni} \xrightarrow{d} \mathrm{N}(0, \Vert\lambda\Vert^{2}) \stackrel{d}{=} \lambda'Z$ (Theorem 5.15) for all $\lambda \in ℝ^{k}$, and Theorem 8.4 concludes.

**Note.** Section 9.3 Multivariate Heterogeneous CLTs. Source passage: Ch_09/Ch_09.md, lines 97-107; proof lines 476-511; manuscript p. 181.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L2080-L2124). Also: [`theorem_9_3_factor`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1001-L1238), [`theorem_9_3`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1240-L1278)

---

[Next part](part_02.md)
