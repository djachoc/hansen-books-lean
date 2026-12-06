[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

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
