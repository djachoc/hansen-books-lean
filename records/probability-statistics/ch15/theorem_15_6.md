[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.6

**Depends on:** Definition (15.7 positive-part James-Stein estimator), Definition (15.4 James-Stein estimator), Definition (15.2 weighted mean squared error)

**Regime.** Normal initial estimator with mean θ and covariance V, K > 2 and James-Stein coefficient K−2, inherited: Theorem 15.3.

**Delivers.** Strictly smaller weighted MSE for the positive-part estimator than for the unadjusted James-Stein estimator.

**Statement.**
**Theorem 15.6** Under the assumptions of Theorem 15.3

$$
    \mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta}^{+}\right]\lt\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] . \qquad (15.8)
$$

**Proof.**
It will be convenient to denote $Q _ {K}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}$. Observe that

$$
    \begin{aligned}
    (\widetilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\widetilde{\theta}-\theta)-\left(\widetilde{\theta}^{+}-\theta\right)^{\prime} 𝑽^{-1}\left(\widetilde{\theta}^{+}-\theta\right) & =\widetilde{\theta}^{\prime} 𝑽^{-1} \widetilde{\theta}-\widetilde{\theta}^{+\prime} 𝑽^{-1} \widetilde{\theta}^{+}-2 \theta^{\prime}\left(\widetilde{\theta}-\widetilde{\theta}^{+}\right) \cr
    & =\left(\widetilde{\theta}^{\prime} 𝑽^{-1} \widetilde{\theta}-\widetilde{\theta}^{+\prime} 𝑽^{-1} \widetilde{\theta}^{+}-2 \theta^{\prime}\left(\widetilde{\theta}-\widetilde{\theta}^{+}\right)\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & =\left(\widetilde{\theta}^{\prime} 𝑽^{-1} \widetilde{\theta}-2 \theta^{\prime} \widetilde{\theta}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & \geq 2 \theta^{\prime} \widetilde{\theta} \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & =2 \theta^{\prime} \widehat{\theta}\left(1-\frac{(K-2)}{Q _ {K}}\right) \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace \cr
    & \geq 0 .
    \end{aligned}
$$

The second equality holds because the expression is identically zero on the event $Q _ {K} \geq K-2$. The third equality holds because $\widetilde{\theta}^{+}=0$ on the event $Q _ {K}\lt K-2$. The first inequality is strict unless $\widetilde{\theta}=0$ which is a probability zero event. The following equality substitutes the definition of $\widetilde{\theta}$. The final inequality is the fact that $(K-2) / Q _ {K}\gt1$ on the event $Q _ {K} \geq K-2$.

Taking expectations we find mse $[\widetilde{\theta}]-$ mse $\left[\widetilde{\theta}^{+}\right]\gt0$ as claimed.

**Note (printed slip).** In the proof, the first line of the displayed chain prints the cross term as $-2 \theta^{\prime}(\widetilde{\theta}-\widetilde{\theta}^{+})$. Expanding the two quadratic forms on the left, which are weighted by $𝑽^{-1}$, gives $-2 \theta^{\prime} 𝑽^{-1}(\widetilde{\theta}-\widetilde{\theta}^{+})$; the $𝑽^{-1}$ is likewise missing after $\theta^{\prime}$ in the four lines that follow.

**Note (printed slip).** In the proof, the fourth line of the displayed chain is printed as $\geq 2 \theta^{\prime} \widetilde{\theta} \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace$. Dropping the nonnegative quadratic form from the third line leaves the cross term with its minus sign, $\geq-2 \theta^{\prime} \widetilde{\theta} \mathbb{1}\left\lbrace Q _ {K}\lt K-2\right\rbrace$, and the fifth line inherits the same missing sign.

**Note (printed slip).** The explanation after the displayed chain says the final inequality holds because $(K-2) / Q _ {K}\gt1$ “on the event $Q _ {K} \geq K-2$”. The ratio exceeds one on the event $Q _ {K}\lt K-2$, which is the event in the indicator.

**Note (addendum).** The proof presents its chain as holding for every realisation and then takes expectations. With the cross term read as $-2 \theta^{\prime} 𝑽^{-1} \widetilde{\theta}$, the last step (${\geq 0}$) needs $\theta^{\prime} 𝑽^{-1} \widehat{\theta} \geq 0$ on the event $Q _ {K}\lt K-2$, which is not guaranteed: when $\theta^{\prime} 𝑽^{-1} \widehat{\theta}\lt-(K-2-Q _ {K}) / 2$ on that event, the loss of $\widetilde{\theta}$ is smaller than the loss of $\widetilde{\theta}^{+}$. The realisation-by-realisation inequality therefore fails, so (15.8), which compares expectations, is not established by the printed argument.

**Note (addendum).** Mathematical completion (valid proof of $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}^{+}] \lt \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}]$): Complementing the addendum diagnosing the failure of the printed pointwise inequality on $\lbrace Q _ {K} \lt K - 2\rbrace$, a valid expectation proof (Baranchik (1964); Lehmann and Casella (1998, Theorem 5.5.4); Tsybakov (2009, Lemma 3.9) and Tsybakov (2009, Lemma A.6); companion `hansen_2022_econometrics :: Theorem 28.13`) proceeds as follows. Let $𝑽 \gt 0$, $z = 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ with $\mu = 𝑽^{-1/2}\theta$ (`Theorem 5.15`), and $Q _ {K} = \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = \Vert z\Vert^{2}$. On $\lbrace Q _ {K} \ge K - 2\rbrace$, $\widetilde{\theta}^{+} = \widetilde{\theta}$, so the weighted loss difference $\Delta(z) := (\widetilde{\theta} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta} - \theta) - (\widetilde{\theta}^{+} - \theta)^{\prime}𝑽^{-1}(\widetilde{\theta}^{+} - \theta)$ is zero; on the open ball $B = \lbrace z \in ℝ^{K} : 0 \lt \Vert z\Vert^{2} \lt K - 2\rbrace$, $\widetilde{\theta}^{+} = 0$ and $\widetilde{\theta} = -(\frac{K - 2}{\Vert z\Vert^{2}} - 1)𝑽^{1/2}z$, so expanding properly (retaining $𝑽^{-1}$ and the minus sign) gives $\Delta(z) = \widetilde{\theta}^{\prime}𝑽^{-1}\widetilde{\theta} - 2\theta^{\prime}𝑽^{-1}\widetilde{\theta} = \Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} + 2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)$. For $K \gt 2$, both terms are integrable on $B$ since $\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2} \le (K - 2)^{2}\Vert z\Vert^{-2}$, $2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)\vert\mu^{\prime}z\vert \le 2(K - 2)\Vert\mu\Vert\thinspace\Vert z\Vert^{-1}$, and $𝔼[\Vert z\Vert^{-2}] = J _ {K} \lt \infty$ (`Theorem 15.3`). Because $K \gt 2$, $B$ has positive Gaussian measure and the first term is strictly positive throughout $B$, giving $𝔼[\Vert z\Vert^{2}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)^{2}\mathbb{1} _ {B}(z)] \gt 0$. For the second term, $B = -B$ is symmetric around the origin; substituting $z \mapsto -z$ and averaging the two integrals against $\phi(z - \mu) = (2\pi)^{-K/2}e^{-(\Vert z\Vert^{2} + \Vert\mu\Vert^{2})/2}e^{\mu^{\prime}z}$ gives $𝔼[2(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)\mathbb{1} _ {B}(z)]$ ${} = \int _ {B}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)(\mu^{\prime}z)(\phi(z - \mu) - \phi(-z - \mu))\thinspace dz$ ${} = 2(2\pi)^{-K/2}e^{-\Vert\mu\Vert^{2}/2}\int _ {B}(\frac{K - 2}{\Vert z\Vert^{2}} - 1)e^{-\Vert z\Vert^{2}/2}(\mu^{\prime}z)\sinh(\mu^{\prime}z)\thinspace dz$ ${} \ge 0$, since $\frac{K - 2}{\Vert z\Vert^{2}} - 1 \gt 0$ on $B$ and $u\sinh u \ge 0$ for all $u \in ℝ$ (strictly ${\gt 0}$ a.e. when ${\theta \ne 0}$; cf. Tsybakov (2009, Lemma A.6)'s conditional identity $\mu _ {1}𝔼[z _ {1} \mid z _ {1}^{2} = a^{2}] = a\mu _ {1}\tanh(a\mu _ {1}) \gt 0$, which holds for any shrinkage constant $c \gt 0$). Summing the two expectations establishes $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] - \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}^{+}] = 𝔼[\Delta(z)] \gt 0$ for every $\theta \in ℝ^{K}$.

**Note.** Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 231-235; proof lines 335-350; manuscript p. 310.

**Note (references).** (1) Baranchik, Alvin J. (1964): “Multiple regression and estimation of the mean of a multivariate normal distribution,” Technical Report 51, Department of Statistics, Stanford University. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/PositivePartDominance.lean#L218-L612)
