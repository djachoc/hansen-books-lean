[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.3

**Depends on:** Definition 6.2

**Regime.** i.i.d. random vectors with finite second moment.

**Delivers.** Multivariate normal limit for the centered sample mean scaled by the square root of the sample size.

**Statement.**
**Theorem 6.3 Multivariate Lindeberg**-**Lévy Central Limit Theorem (CLT)**. If $Y _ {i} \in ℝ^{k}$ are i.i.d. and $𝔼\Vert Y\Vert^{2}\lt\infty$, then as $n \rightarrow \infty$

$$
    \sqrt{n}(\bar{Y}-\mu) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑽)
$$

where $\mu=𝔼[Y]$ and $𝑽=𝔼\left[(Y-\mu)(Y-\mu)^{\prime}\right]$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of Multivariate Lindeberg–Lévy CLT): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$) with $𝔼\Vert Y\Vert^{2} \lt \infty$ (the second-moment hypothesis is sharp at $\sqrt{n}$ scaling: for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, $n^{-1/2}\sum _ {i=1}^{n} Y _ {i} \stackrel{d}{=} \sqrt{n}Y _ {1}$ diverges in probability). By Cauchy–Schwarz, $𝔼\Vert Y\Vert \le (𝔼\Vert Y\Vert^{2})^{1/2} \lt \infty$ and $\vert(Y _ {a} - \mu _ {a})(Y _ {b} - \mu _ {b})\vert \le \Vert Y - \mu\Vert^{2}$ with $𝔼\Vert Y - \mu\Vert^{2} = 𝔼\Vert Y\Vert^{2} - \Vert\mu\Vert^{2} \lt \infty$, so $\mu = 𝔼[Y] \in ℝ^{k}$ and $𝑽 = 𝔼[(Y - \mu)(Y - \mu)^{\prime}] \in ℝ^{k \times k}$ are finite with $𝑽$ symmetric positive semidefinite ($\lambda^{\prime}𝑽\lambda = 𝔼[(\lambda^{\prime}(Y - \mu))^{2}] \ge 0$). Fix any unit vector $\lambda \in ℝ^{k}$ ($\lambda^{\prime}\lambda = 1$) and set $U _ {i} := \lambda^{\prime}(Y _ {i} - \mu)$, which are i.i.d. real random variables with $𝔼[U _ {1}] = 0$ and $𝔼[U _ {1}^{2}] = \sigma _ {\lambda}^{2} := \lambda^{\prime}𝑽\lambda \in [0, \infty)$. Using the integral-by-parts Taylor bound $\vert e^{iu} - 1 - iu + \frac{1}{2}u^{2}\vert = \vert-\int _ {0}^{u}(u - s)(e^{is} - 1)\thinspace ds\vert \le \min(\vert u\vert^{3}/6, u^{2})$ ($u \in ℝ$) on $\varphi _ {U}(s) := 𝔼[e^{isU _ {1}}]$, we obtain $\vert\varphi _ {U}(s) - (1 - \frac{1}{2}\sigma _ {\lambda}^{2}s^{2})\vert \le s^{2}𝔼[U _ {1}^{2}\min(\vert s\vert\thinspace\vert U _ {1}\vert/6, 1)] = o(s^{2})$ as $s \to 0$ by `hansen_2022_probabilitystatistics :: Theorem A.26` since $U _ {1}^{2} \in L^{1}$. For any $t \in ℝ$, independence gives $𝔼[e^{it(n^{-1/2}\sum _ {i=1}^{n} U _ {i})}] = a _ {n}^{n}$ where $a _ {n} := \varphi _ {U}(t/\sqrt{n}) = 1 - \frac{\sigma _ {\lambda}^{2}t^{2}}{2n} + o(n^{-1})$ satisfies $\vert a _ {n}\vert \le 1$; comparing with $b _ {n} := \exp(-\sigma _ {\lambda}^{2}t^{2}/(2n)) \in (0, 1]$ via $\vert a _ {n}^{n} - b _ {n}^{n}\vert \le n\vert a _ {n} - b _ {n}\vert$ yields $\varphi _ {n^{-1/2}\sum _ {i=1}^{n} U _ {i}}(t) \to \exp(-\frac{1}{2}\sigma _ {\lambda}^{2}t^{2})$, so Lévy's Continuity Theorem (Billingsley (1995, Theorem 26.3); equivalently, the scalar CLT `hansen_2022_probabilitystatistics :: Theorem 8.3` applied to the i.i.d. $U _ {i}$) gives $\lambda^{\prime}\sqrt{n}(\bar{Y} - \mu) = n^{-1/2}\sum _ {i=1}^{n} U _ {i} \xrightarrow{d} \mathrm{N}(0, \lambda^{\prime}𝑽\lambda) \stackrel{d}{=} \lambda^{\prime}Z$ where $Z \sim \mathrm{N}(0, 𝑽)$. Since this holds for every unit vector $\lambda \in ℝ^{k}$, the Cramér–Wold device (`hansen_2022_probabilitystatistics :: Theorem 8.4` and `hansen_2022_probabilitystatistics :: Theorem 8.5`; Billingsley (1995, Theorem 29.4)) yields $\sqrt{n}(\bar{Y} - \mu) \xrightarrow{d} \mathrm{N}(0, 𝑽)$.

**Note.** The sample mean is the average displayed in the weak law in Section 6.3. Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 43-49; manuscript p. 157.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L114-L130)
