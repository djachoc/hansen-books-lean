[Econometrics: records](../README.md) / [`ch22`](README.md)

### Theorem 22.2

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.3 population criterion and identification), Definition 22.1, hansen_2022_probabilitystatistics :: Theorem 18.2

**Regime.** i.i.d. $(Y _ i, X _ i)$; $\rho(Y, X, \theta)$ almost surely continuous on compact $\Theta$; integrable dominating envelope $\vert\rho(Y, X, \theta)\vert \le G(Y, X)$ with $𝔼[G(Y, X)] \lt \infty$.

**Delivers.** Uniform convergence in probability $\sup _ {\theta \in \Theta} \vert S _ n(\theta) - S(\theta)\vert \xrightarrow{p} 0$.

**Statement.**
**Theorem 22.2 Uniform Law of Large Numbers (ULLN)** Assume

1. $\left(Y _ {i}, X _ {i}\right)$ are i.i.d.
2. $\rho(Y, X, \theta)$ is continuous in $\theta \in \Theta$ with probability one.
3. $\vert\rho(Y, X, \theta)\vert \leq G(Y, X)$ where $𝔼[G(Y, X)]\lt\infty$.
4. $\Theta$ is compact.

Then $\sup _ {\theta \in \Theta}\left\vert S _ {n}(\theta)-S(\theta)\right\vert \xrightarrow[p]{ } 0$.

**Proof.** Not proved in source. The book says: "Theorem 22.2 is established in Theorem 18.2 of Probability and Statistics for Economists."

**Note (addendum).** Mathematical completion (omitted proof of ULLN): Assume $(y, x) \mapsto \rho(y, x, \theta)$ is Borel measurable for each $\theta \in \Theta$ and $G(Y, X) \ge 0$ is measurable with $𝔼[G(Y, X)] \lt \infty$. First, $\vert S(\theta)\vert \le 𝔼[G(Y, X)] \lt \infty$, and for any $\theta _ {m} \to \theta$ in $\Theta$, $\rho(Y, X, \theta _ {m}) \to \rho(Y, X, \theta)$ a.s. (Condition 2) with $\vert\rho(Y, X, \theta _ {m})\vert \le G(Y, X) \in L^{1}$ (Condition 3), so the Dominated Convergence Theorem shows $S : \Theta \to ℝ$ is continuous on $\Theta$. For each $\theta \in \Theta$ and ${\delta \gt 0}$, define the open-ball modulus $\Delta _ {\delta}(Y, X, \theta) := \sup _ {\theta' \in \Theta : \Vert\theta' - \theta\Vert \lt \delta} \vert\rho(Y, X, \theta') - \rho(Y, X, \theta)\vert$ (measurable for the completed probability, being a.s. equal to the supremum over a countable dense subset of $\lbrace\theta' \in \Theta : \Vert\theta' - \theta\Vert \lt \delta\rbrace$ because $\Theta \subset ℝ^{k}$ is separable and $\rho(Y, X, \cdot)$ is a.s. continuous on $\Theta$). By Condition 2, $\Delta _ {\delta}(Y, X, \theta) \downarrow 0$ a.s. as ${\delta \downarrow 0}$, and $0 \le \Delta _ {\delta}(Y, X, \theta) \le 2G(Y, X) \in L^{1}$, so DCT gives $\lim _ {\delta \downarrow 0} 𝔼[\Delta _ {\delta}(Y, X, \theta)] = 0$. Fix ${\varepsilon \gt 0}$; for each $\theta \in \Theta$, pick $\delta(\theta) \gt 0$ such that $𝔼[\Delta _ {\delta(\theta)}(Y, X, \theta)] \lt \varepsilon/3$ and $\vert S(\theta') - S(\theta)\vert \lt \varepsilon/3$ whenever $\theta' \in \Theta$ satisfies $\Vert\theta' - \theta\Vert \lt \delta(\theta)$. By compactness of $\Theta$ (Condition 4), $\lbrace B(\theta, \delta(\theta))\rbrace _ {\theta \in \Theta}$ has a finite subcover $B(\theta _ {1}, \delta _ {1}), \dots, B(\theta _ {M}, \delta _ {M})$. Every $\theta \in \Theta$ lies in some $B(\theta _ {j}, \delta _ {j})$, giving $\vert S _ {n}(\theta) - S(\theta)\vert \le \frac{1}{n}\sum _ {i=1}^{n}\Delta _ {\delta _ {j}}(Y _ {i}, X _ {i}, \theta _ {j}) + \vert S _ {n}(\theta _ {j}) - S(\theta _ {j})\vert + \vert S(\theta) - S(\theta _ {j})\vert$, hence $\sup _ {\theta \in \Theta}\vert S _ {n}(\theta) - S(\theta)\vert \le \max _ {1 \le j \le M}\bigl\vert\frac{1}{n}\sum _ {i=1}^{n}\Delta _ {\delta _ {j}}(Y _ {i}, X _ {i}, \theta _ {j}) - 𝔼[\Delta _ {\delta _ {j}}(Y, X, \theta _ {j})]\bigr\vert + \max _ {1 \le j \le M}\vert S _ {n}(\theta _ {j}) - S(\theta _ {j})\vert + \frac{2\varepsilon}{3}$. Applying the i.i.d. WLLN (`Theorem 6.1`) to each of these ${2}M$ integrable sample means shows both finite maxima are $o _ {p}(1)$, so $ℙ[\sup _ {\theta \in \Theta}\vert S _ {n}(\theta) - S(\theta)\vert \gt \varepsilon] \to 0$ (Jennrich (1969, Theorem 2); Newey and McFadden (1994, Lemma 2.4)).

**Note.** The dominating function $G(Y, X)$ in Condition 3 is called an envelope. The text remarks that the ULLN extends to time series and clustered samples, citing Hansen and Lee (2019) for the clustered case. Section 22.5 Uniform Law of Large Numbers. Source passage: Ch_22/Ch_22.md, lines 119-126; manuscript p. 764.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (3) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch22/MEstimators.lean#L63-L128)
