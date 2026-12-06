[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.4

**Depends on:** Definition (20.9 normalized regressor length), Definition (20.10 sample and standardized design matrices), Assumption 20.1, Definition (20.10 spectral norm)

**Regime.** i.i.d. sample (used in proof); n, K -> infinity; inherited: Assumption 20.1 (proved in text under stronger zeta_K^2 K / n -> 0)

**Delivers.** spectral-norm convergence in probability &#124;&#124;Q_tilde_K - I_K&#124;&#124; ->\_p 0

**Statement.**
**Theorem 20.4** If Assumption 20.1 holds then

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert \xrightarrow{p} 0 . \qquad (20.19)
$$

**Referenced equations:**

$$
    \left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{1 / 2} \leq \zeta _ {K} . \qquad (20.17)
$$

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\Vert 𝑨\Vert _ {F} . \qquad (\text{A.18})
$$

**Proof.**
We provide a proof under the stronger assumption $\zeta _ {K}^{2} K / n \rightarrow 0$. (The proof presented by Belloni, Chernozhukov, Chetverikov, and Kato (2015) requires a more advanced treatment.) Let $\Vert 𝑨\Vert _ {F}$ denote the Frobenius norm (see Section A.23), and write the $j^{\text {th }}$ element of $\widetilde{X} _ {K i}$ as $\widetilde{X} _ {j K i}$. Using (A.18),

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert^{2} \leq\left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert _ {F}^{2}=\sum _ {j=1}^{K} \sum _ {\ell=1}^{K}\left(\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}-𝔼\left[\widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}\right]\right)\right)^{2} .
$$

Then

$$
    \begin{aligned}
    𝔼\left[\left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert^{2}\right] & \leq \sum _ {j=1}^{K} \sum _ {\ell=1}^{K} \mathop{\mathrm{var}}\nolimits\left[\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}\right] \cr
    & =\frac{1}{n} \sum _ {j=1}^{K} \sum _ {\ell=1}^{K} \mathop{\mathrm{var}}\nolimits\left[\widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}\right] \cr
    & \leq \frac{1}{n} 𝔼\left[\sum _ {j=1}^{K} \mkern0mu \widetilde{X} _ {j K i}^{2} \mkern0mu \sum _ {\ell=1}^{K} \mkern0mu \widetilde{X} _ {\ell K i}^{2}\right] \cr
    & =\frac{1}{n} 𝔼\left[\left(\widetilde{X} _ {K i}^{\prime} \widetilde{X} _ {K i}\right)^{2}\right] \cr
    & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[\widetilde{X} _ {K i}^{\prime} \widetilde{X} _ {K i}\right]=\frac{\zeta _ {K}^{2} K}{n} \rightarrow 0
    \end{aligned}
$$

where final lines use (20.17), $𝔼\left[\tilde{X} _ {K i}^{\prime} \tilde{X} _ {K i}\right]=K$, and $\zeta _ {K}^{2} K / n \rightarrow 0$. Markov's inequality implies (20.19).

**Note (addendum).** Mathematical completion (valid proof of Gram-matrix convergence under `Assumption 20.1`): Assume $(X _ {i}) _ {i=1}^{n}$ are i.i.d. with $ℙ[X _ {i} \in S] = 1$ and $K = K _ {n} \to \infty$ (for bounded $K$, entrywise WLLN `Theorem 6.1` already yields $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \xrightarrow{p} 0$ since $𝔼\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{4} \le \zeta _ {K}^{2}K \lt \infty$). Hansen's printed proof uses the Frobenius-to-spectral inequality $\Vert 𝑨\Vert \le \Vert 𝑨\Vert _ {F}$ (Newey (1997, Theorem 1); Li and Racine (2007, Lemma 15.2)), which gives $𝔼\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert _ {F}^{2} \le \frac{\zeta _ {K}^{2}K}{n}$ and therefore proves $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \xrightarrow{p} 0$ only under the stronger rate $\frac{\zeta _ {K}^{2}K}{n} \to 0$ ($K^{3}/n \to 0$ for polynomials, $K^{2}/n \to 0$ for splines). To prove `Theorem 20.4` under `Assumption 20.1`'s sharper condition $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$, apply the Matrix Bernstein inequality (Tropp (2012, Theorem 1.4); Wainwright (2019, Lemma 6.13, Theorem 6.17, and Corollary 6.20); Belloni, Chernozhukov, Chetverikov, and Kato (2015, Lemma 6.2)): write $\widetilde{𝑸} _ {K} - 𝑰 _ {K} = \frac{1}{n}\sum _ {i=1}^{n}𝑾 _ {i}$ where $𝑾 _ {i} := \widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime} - 𝑰 _ {K}$ are independent zero-mean symmetric $K \times K$ matrices. Because $\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}$ has rank at most ${1}$ with nonzero eigenvalue $\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{2} = \zeta _ {K}(X _ {i})^{2} \le \zeta _ {K}^{2}$ a.s., $𝟎 \preceq \widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime} \preceq \zeta _ {K}^{2}𝑰 _ {K}$ and hence $-𝑰 _ {K} \preceq 𝑾 _ {i} \preceq (\zeta _ {K}^{2} - 1)𝑰 _ {K}$ a.s.; since $\zeta _ {K}^{2} \ge K \ge 2$ eventually, $\Vert 𝑾 _ {i}\Vert \le \max(1, \zeta _ {K}^{2} - 1) \le \zeta _ {K}^{2} =: b$ a.s., while the matrix variance satisfies $𝟎 \preceq 𝔼[𝑾 _ {i}^{2}] = 𝔼[\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{2}\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}] - 𝑰 _ {K} \preceq \zeta _ {K}^{2}𝔼[\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}] - 𝑰 _ {K} = (\zeta _ {K}^{2} - 1)𝑰 _ {K} \preceq \zeta _ {K}^{2}𝑰 _ {K}$, giving $v^{2} := \Vert\frac{1}{n}\sum _ {i=1}^{n}𝔼[𝑾 _ {i}^{2}]\Vert \le \zeta _ {K}^{2}$. Using $𝑾 _ {i}^{j} \preceq b^{j-2}𝑾 _ {i}^{2}$ ($j \ge 2$) to bound the matrix mgf $𝔼\exp(\lambda 𝑾 _ {i}) \preceq \exp(\frac{\lambda^{2}𝔼[𝑾 _ {i}^{2}]}{2(1 - b\vert\lambda\vert/3)})$ for $\vert\lambda\vert \lt 3/b$ and iterating Lieb's trace-exponential concavity (Wainwright (2019, Lemma 6.13)), Matrix Bernstein yields for every $t \gt 0$ that $ℙ[\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \ge t] \le 2K\exp(-\frac{nt^{2}}{2(v^{2} + bt/3)}) \le 2\exp\bigl((\log K)\bigl[1 - \frac{t^{2}}{2(1 + t/3)}\frac{n}{\zeta _ {K}^{2}\log K}\bigr]\bigr) \to 0$ as $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$, so in fact $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert = O _ {p}(\zeta _ {K}\sqrt{\log(K)/n}) = o _ {p}(1)$. (The $\log K$ factor is unavoidable under bounded-support norm conditions alone—see spiked bounded designs in Wainwright (2019, Example 6.22)—and drops out only when $\widetilde{X} _ {Ki}$ is sub-Gaussian with dimension-free parameter, where $\epsilon$-net bounds give $O _ {p}(\sqrt{K/n})$ via Wainwright (2019, Theorem 6.5).)

**Note.** The proof in Section 20.31 establishes (20.19) under the stronger rate condition $\zeta _ K^2 K / n \rightarrow 0$ (assuming i.i.d. observations) via the Frobenius norm bound (A.18) and Markov's inequality, and refers to Belloni, Chernozhukov, Chetverikov, and Kato (2015, Lemma 6.2) for the stated $\zeta _ K^2 \log(K) / n \rightarrow 0$ condition. Attributed in text to Belloni, Chernozhukov, Chetverikov, and Kato (2015, Lemma 6.2). Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 436-440; proof lines 1106-1124; manuscript p. 719.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Kengo Kato (2015): “Some new asymptotic theory for least squares series: Pointwise and uniform results,” *Journal of Econometrics*, 186, 345-366. · [DOI 10.1016/j.jeconom.2015.02.014](https://doi.org/10.1016/j.jeconom.2015.02.014) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0) (4) Tropp, Joel A. (2012): “User-friendly tail bounds for sums of random matrices,” *Foundations of Computational Mathematics*, 12, 389-434. · [DOI 10.1007/s10208-011-9099-z](https://doi.org/10.1007/s10208-011-9099-z) (5) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesGramConcentration.lean#L224-L250)
