[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.1

**Depends on:** Definition (16.2 partial sum process), Definition (16.2 uniform metric), Result (16.2 Functional Central Limit Theorem), Result (16.2 finite-dimensional limit distributions of partial sum process), Definition 16.1, Theorem 14.11, Result (Billingsley's Inequality B.52), hansen_2022_probabilitystatistics :: Definition 18.7, hansen_2022_probabilitystatistics :: Theorem 18.3

**Regime.** Strictly stationary and ergodic vector martingale difference sequence $(e _ t, ℱ _ t)$ with finite covariance matrix $\Sigma = 𝔼[e _ t e _ t'] \lt \infty$.

**Delivers.** Functional weak convergence $S _ n(r) \xrightarrow{d} B(r)$ over $r \in [0, 1]$ to a vector Brownian motion with covariance matrix $\Sigma$.

**Statement.**
**Theorem 16.1 Weak Convergence of Partial Sum Process** If $\left(e _ {t}, ℱ _ {t}\right)$ is a strictly stationary and ergodic MDS and $\Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right]\lt\infty$ then as a function over $r \in[0,1], S _ {n}(r) \xrightarrow[d]{ } B(r)$, a Brownian motion with covariance matrix $\Sigma$.

**Referenced equations:**

$$
    ℙ\left[\max _ {1 \leq i \leq n}\left\vert S _ {i}\right\vert\gt\sigma _ {n} \lambda\right] \leq 2 ℙ\left[\left\vert S _ {n}\right\vert\gt\frac{\sigma _ {n} \lambda}{2}\right] . \qquad (\text{B.52})
$$

**Proof.**
In the text we showed that the limit distributions of $S _ {n}$ coincide with those of $B$. To appeal to the Functional Central Limit Theorem (Theorem 18.3 of *Probability and Statistics for Economists*) we need to verify that $S _ {n}$ is asymptotically equicontinuous (see Definition 18.7 of *Probability and Statistics for Economists*). For simplicity we focus on the scalar case $e _ {t} \in ℝ$.

Assume without loss of generality that $\sigma^{2}=1$. Take any ${0\lt\eta\lt1}$ and ${0\lt\epsilon\lt1}$. Set $\delta \leq \epsilon \eta^{4} / 48^{2}$. Note that

$$
    \sup _ {\left\vert r _ {2}-r _ {1}\right\vert \leq \delta}\left\vert S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)\right\vert \leq 2 \sup _ {0 \leq j \leq\lfloor 1 / \delta\rfloor} \sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(j \delta+r)-S _ {n}(j \delta)\right\vert .
$$

Then

$$
    \begin{aligned}
    ℙ\left[\sup _ {\left\vert r _ {2}-r _ {1}\right\vert \leq \delta}\left\vert S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)\right\vert\gt\eta\right] & \leq ℙ\left[\bigcup _ {j=0}^{\lfloor 1 / \delta\rfloor} \sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(j \delta+r)-S _ {n}(j \delta)\right\vert\gt\frac{\eta}{2}\right] \cr
    & \leq \sum _ {j=0}^{\lfloor 1 / \delta\rfloor} ℙ\left[\sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(j \delta+r)-S _ {n}(j \delta)\right\vert\gt\frac{\eta}{2}\right] \cr
    & \leq\left(\frac{1}{\delta}+1\right) ℙ\left[\sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(r)\right\vert\gt\frac{\eta}{2}\right] \cr
    & =\left(\frac{1}{\delta}+1\right) ℙ\left[\max _ {i \leq\lfloor n \delta\rfloor}\left\vert\frac{1}{\sqrt{n}} \sum _ {t=1}^{i} e _ {t}\right\vert\gt\frac{\eta}{2}\right] \cr
    & \leq 2\left(\frac{1}{\delta}+1\right) ℙ\left[\left\vert\frac{1}{\sqrt{n}} \sum _ {t=1}^{\lfloor n \delta\rfloor} e _ {t}\right\vert\gt\frac{\eta}{4}\right] .
    \end{aligned}
$$

The final inequality is Billingsley's (B.52) which holds because $\delta\lt\eta / 4 \sqrt{2}$ under the assumptions. Our statement (B.52) of Billingsley's inequality assumes that $e _ {t}$ is an i.i.d. sequence; the result can be extended to a MDS sequence.

The CLT implies that $n^{-1 / 2} \sum _ {t=1}^{\lfloor n \delta\rfloor} e _ {t} \xrightarrow[d]{ } Z _ {\delta} \sim \mathrm{N}(0, \delta)$. For $n$ sufficiently large the final line is bounded by

$$
    \frac{3}{\delta} ℙ\left[\left\vert Z _ {\delta}\right\vert\gt\frac{\eta}{4}\right]=\frac{3}{\delta} ℙ\left[Z _ {\delta}^{4}\gt\frac{\eta^{4}}{16^{2}}\right] \leq \frac{3}{\delta} \frac{16^{2}}{\eta^{4}} 𝔼\left[Z^{4}\right]=\frac{48^{2}}{\eta^{4}} \delta=\epsilon . \qquad (16.25)
$$

The first inequality is Markov's, the following equality $𝔼\left[Z _ {\delta}^{4}\right]=3 \delta^{2}$, and the final equality is the assumption $\delta=\epsilon \eta^{4} / 48^{2}$. This shows that $S _ {n}$ satisfies the definition of asymptotic equicontinuity.

**Note (printed slip).** In the proof's Markov inequality display (16.25), the fourth moment prints $𝔼[Z^4]$ without the subscript $\delta$; read $𝔼[Z _ \delta^4]$, matching the sentence immediately following (16.25).

**Note (addendum).** Mathematical completion: The printed proof invokes `Result (Billingsley's Inequality B.52)` (which relies on independence of increments and can fail for general MDS without conditional-variance control) and treats only $m = 1$, while also shifting $\sup _ {0 \le r \le \delta}\vert S _ {n}(j\delta + r) - S _ {n}(j\delta)\vert \stackrel{d}{=} \sup _ {0 \le r \le \delta}\vert S _ {n}(r)\vert$ slightly across non-integer $nj\delta$. For a self-contained Lean-4 proof valid for any strictly stationary, ergodic MDS $(e _ {t}, ℱ _ {t})$ in $ℝ^{m}$ with $𝔼\Vert e _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$: (1) *Measurability of discrete maxima*: Because $S _ {n}$ is constant on $[k/n, (k+1)/n)$, $\sup _ {\vert r _ {2} - r _ {1}\vert \le \delta}\Vert S _ {n}(r _ {2}) - S _ {n}(r _ {1})\Vert$ is a maximum over finitely many pairs $(k _ {1}, k _ {2}) \in \lbrace0, \dots, n\rbrace^{2}$ and hence $ℱ _ {n}$-measurable. (2) *Reduction to* $m = 1$: Fix $c \in ℝ^{m}$ with $\Vert c\Vert = 1$ and put $\widetilde{e} _ {t} := c^{\prime}e _ {t}$. By Brown (1971, Theorem 3) (see also Hall and Heyde (1980, Theorem 4.1)), strict stationarity and ergodicity of $(\widetilde{e} _ {t}, ℱ _ {t})$ imply both the ergodic conditional variance law $\frac{1}{n}\sum _ {t=1}^{\lfloor nr \rfloor}𝔼[\widetilde{e} _ {t}^{2} \mid ℱ _ {t-1}] \xrightarrow{p} r\sigma _ {c}^{2}$ ($\sigma _ {c}^{2} = c^{\prime}\Sigma c$) uniformly on $r \in [0, 1]$ and the Lindeberg condition $\frac{1}{n}\sum _ {t=1}^{n}𝔼[\widetilde{e} _ {t}^{2}\mathbb{1}\lbrace\vert\widetilde{e} _ {t}\vert \gt \varepsilon\sqrt{n}\rbrace] = 𝔼[\widetilde{e} _ {1}^{2}\mathbb{1}\lbrace\vert\widetilde{e} _ {1}\vert \gt \varepsilon\sqrt{n}\rbrace] \to 0$; stopping the martingale at the first time the cumulative conditional variance exceeds $j\delta\sigma _ {c}^{2} + \delta\sigma _ {c}^{2}$ and applying Doob's $L^{2}$/fourth-moment martingale maximal inequality on truncated summands (Hall and Heyde (1980, Theorem 2.11)) yields asymptotic equicontinuity of $c^{\prime}S _ {n}$ without assuming i.i.d. increments. (3) *Vector lift*: Choosing $c$ to be each standard basis vector $u _ {1}, \dots, u _ {m}$ of $ℝ^{m}$, $\sup _ {\vert r _ {2}-r _ {1}\vert \le \delta}\Vert S _ {n}(r _ {2}) - S _ {n}(r _ {1})\Vert \le \sum _ {\ell=1}^{m}\sup _ {\vert r _ {2}-r _ {1}\vert \le \delta}\vert u _ {\ell}^{\prime}(S _ {n}(r _ {2}) - S _ {n}(r _ {1}))\vert$ proves vector asymptotic equicontinuity; combining with `Result (16.2 finite-dimensional limit distributions of partial sum process)` and `Result (16.2 Functional Central Limit Theorem)` gives $S _ {n} \xrightarrow{d} B$ (cf. the martingale-difference FCLT of Davidson (1994, Theorem 27.14)). Note ergodicity is indispensable: if $\sigma \sim \mathrm{Rademacher}\pm 1$ is drawn once at $t = 0$ and $e _ {t} = (1 + \sigma)\varepsilon _ {t}$ with $\varepsilon _ {t} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $(e _ {t}, ℱ _ {t})$ is a strictly stationary MDS, yet $S _ {n}$ converges to a non-Gaussian scale mixture $(1 + \sigma)W$ rather than Brownian motion.

**Note.** The proof in Section 16.22 verifies asymptotic equicontinuity for the scalar case (noting that Billingsley's inequality (B.52) is stated in Appendix B for i.i.d. summands and extends to martingale differences) and combines it with the finite-dimensional limit distributions established in Result (16.2 finite-dimensional limit distributions of partial sum process). For a random walk $Y _ t = Y _ 0 + S _ t$ with $Y _ 0$ finite almost surely, $n^{-1/2} Y _ {\lfloor nr \rfloor} = S _ n(r) + o _ p(1) \xrightarrow{d} B(r)$. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 78-78; proof lines 1369-1397; manuscript p. 551.

**Note (references).** (1) Brown, B. M. (1971). "Martingale central limit theorems." The Annals of Mathematical Statistics, 42(1), 59-66. https://doi.org/10.1214/aoms/1177693494 — full paper (Sections 1-7). (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/MartingaleFunctionalLimit.lean#L12-L24). Also: [`theorem_16_1_forall`](../../../lean/Hansen_METRICS/Ch16/MartingaleFunctionalLimit.lean#L26-L37)
