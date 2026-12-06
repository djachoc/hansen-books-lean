[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.4

**Depends on:** Definition 6.2

**Regime.** Rowwise independent centered random vectors, positive minimum eigenvalue of the summed covariance matrix and the Lindeberg condition (6.2).

**Delivers.** Convergence in distribution of the covariance-standardized row sum to the standard multivariate normal.

**Statement.**
**Theorem 6.4 Multivariate Lindeberg CLT**. Suppose that for all $n, Y _ {n i} \in ℝ^{k}, i=$ $1, \ldots, r _ {n}$, are independent but not necessarily identically distributed with expectations $𝔼\left[Y _ {n i}\right]=0$ and variance matrices $𝑽 _ {n i}=𝔼\left[Y _ {n i} Y _ {n i}^{\prime}\right]$. Set $\overline{𝑽} _ {n}=\sum _ {i=1}^{n} 𝑽 _ {n i}$. Suppose $\nu _ {n}^{2}=\lambda _ {\text {min }}\left(\overline{𝑽} _ {n}\right)\gt0$ and for all ${\epsilon\gt0}$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert Y _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (6.2)
$$

Then as $n \rightarrow \infty$

$$
    \overline{𝑽} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} Y _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right) .
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (printed slip).** The statement prints “Set V̄\_n = Σ\_{i=1}^{n} V_ni”, with upper limit n. The row is indexed i = 1, ..., r_n, and both the Lindeberg condition (6.2) and the normalized sum in the conclusion run to r_n; read the upper limit of the covariance sum as r_n, so that V̄\_n is the covariance matrix of the row sum.

**Note (addendum).** Mathematical completion (omitted proof of Multivariate Lindeberg CLT): Assume for each $n \ge 1$ that $r _ {n} \ge 1$ and $Y _ {n1}, \dots, Y _ {nr _ {n}}$ are mutually independent Borel-measurable $ℝ^{k}$-valued random vectors on $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ with $𝔼\Vert Y _ {ni}\Vert^{2} \lt \infty$, $𝔼[Y _ {n i}] = 0$, $𝑽 _ {ni} = 𝔼[Y _ {ni}Y _ {ni}^{\prime}]$, and row covariance sum $\overline{𝑽} _ {n} = \sum _ {i=1}^{r _ {n}} 𝑽 _ {ni}$ (reading upper limit $r _ {n}$ in place of the printed $n$), with $\nu _ {n}^{2} = \lambda _ {\min}(\overline{𝑽} _ {n}) \gt 0$ for all sufficiently large $n$, and let $\overline{𝑽} _ {n}^{1/2}$ solve $\overline{𝑽} _ {n}^{1/2}\overline{𝑽} _ {n}^{1/2\prime} = \overline{𝑽} _ {n}$ (`hansen_2022_probabilitystatistics :: Definition (9.11 matrix square root)`). Condition (6.2) cannot be omitted: for $k = 1$, $r _ {n} = n$, $Y _ {n1} \sim \mathrm{Uniform}(-\sqrt{3}, \sqrt{3})$, and $Y _ {n2} = \dots = Y _ {nn} = 0$, $\overline{V} _ {n} = 1 \gt 0$ yet $\overline{V} _ {n}^{-1/2}\sum _ {i=1}^{n} Y _ {ni} = Y _ {n1} \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} \mathrm{N}(0, 1)$. *Proof* (`hansen_2022_probabilitystatistics :: Theorem 9.1` and `hansen_2022_probabilitystatistics :: Theorem 9.3`; Billingsley (1995, Theorem 27.2)): Fix any $\lambda \in ℝ^{k}$ with $\Vert\lambda\Vert = 1$ and set $U _ {ni} := \lambda^{\prime}\overline{𝑽} _ {n}^{-1/2}Y _ {ni}$. Then $U _ {n1}, \dots, U _ {nr _ {n}}$ are mutually independent with $𝔼[U _ {n i}] = 0$, variances $s _ {ni}^{2} := 𝔼[U _ {ni}^{2}] = \lambda^{\prime}\overline{𝑽} _ {n}^{-1/2}𝑽 _ {ni}(\overline{𝑽} _ {n}^{-1/2})^{\prime}\lambda$, and $\sum _ {i=1}^{r _ {n}} s _ {ni}^{2} = \Vert\lambda\Vert^{2} = 1$. Since $\overline{𝑽} _ {n}^{1/2\prime}\overline{𝑽} _ {n}^{1/2}$ is similar to $\overline{𝑽} _ {n}$, Cauchy–Schwarz gives $U _ {ni}^{2} \le \Vert(\overline{𝑽} _ {n}^{-1/2})^{\prime}\lambda\Vert^{2}\Vert Y _ {ni}\Vert^{2} \le \Vert Y _ {ni}\Vert^{2}/\lambda _ {\min}(\overline{𝑽} _ {n}) = \Vert Y _ {ni}\Vert^{2}/\nu _ {n}^{2}$, so $\lbrace U _ {ni}^{2} \ge \epsilon\rbrace \subseteq \lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$ and $L _ {n}(\epsilon) := \sum _ {i=1}^{r _ {n}} 𝔼[U _ {ni}^{2}\mathbb{1}\lbrace U _ {ni}^{2} \ge \epsilon\rbrace] \le \nu _ {n}^{-2}\sum _ {i=1}^{r _ {n}} 𝔼[\Vert Y _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace] \to 0$ for all ${\epsilon \gt 0}$ by (6.2), which also implies $\eta _ {n} := \max _ {1 \le i \le r _ {n}} s _ {ni}^{2} \le \epsilon + L _ {n}(\epsilon) \to 0$ (forcing $r _ {n} \ge \eta _ {n}^{-1} \to \infty$). Fix $t \in ℝ$ and put $\varphi _ {ni}(t) := 𝔼[e^{itU _ {ni}}]$. Using $\vert e^{iu} - (1 + iu - u^{2}/2)\vert \le \min(\vert u\vert^{3}/6, u^{2})$ and $𝔼[U _ {n i}] = 0$ gives $\sum _ {i=1}^{r _ {n}} \vert\varphi _ {ni}(t) - (1 - t^{2}s _ {ni}^{2}/2)\vert \le \frac{\vert t\vert^{3}\sqrt{\epsilon}}{6} + t^{2}L _ {n}(\epsilon) \to 0$ (letting $n \to \infty$ then ${\epsilon \downarrow 0}$), while $0 \le e^{-x} - (1 - x) \le x^{2}/2$ ($x \ge 0$) gives $\sum _ {i=1}^{r _ {n}} \vert e^{-t^{2}s _ {ni}^{2}/2} - (1 - t^{2}s _ {ni}^{2}/2)\vert \le \frac{t^{4}}{8}\eta _ {n} \to 0$. For $t^{2}\eta _ {n} \le 2$, all factors lie in $\lbrace z \in ℂ : \vert z\vert \le 1\rbrace$, so $\vert\prod _ {i=1}^{r _ {n}} \varphi _ {ni}(t) - e^{-t^{2}/2}\vert \le \sum _ {i=1}^{r _ {n}} \vert\varphi _ {ni}(t) - e^{-t^{2}s _ {ni}^{2}/2}\vert \to 0$. By Lévy's Continuity Theorem, $\lambda^{\prime}\overline{𝑽} _ {n}^{-1/2}\sum _ {i=1}^{r _ {n}} Y _ {ni} = \sum _ {i=1}^{r _ {n}} U _ {ni} \xrightarrow{d} \mathrm{N}(0, 1) \stackrel{d}{=} \lambda^{\prime}Z$ ($Z \sim \mathrm{N}(0, 𝑰 _ {k}){}$), and `hansen_2022_probabilitystatistics :: Theorem 8.4` yields $\overline{𝑽} _ {n}^{-1/2}\sum _ {i=1}^{r _ {n}} Y _ {ni} \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$.

**Note.** Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 55-65; manuscript p. 158.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L243-L290). Also: [`theorem_6_4`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L211-L241)
