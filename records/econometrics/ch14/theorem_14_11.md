[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.11

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition 14.4, Definition (14.11 normalized sample mean), Theorem 14.9, hansen_2022_probabilitystatistics :: Theorem 8.4

**Regime.** strictly stationary and ergodic vector martingale difference sequence u_t with E[u_t u_t'] = Sigma < infty

**Delivers.** asymptotic normality S_n = n^{-1/2} sum\_{t=1}^n u_t ->\_d N(0, Sigma)

**Statement.**
**Theorem 14.11 MDS CLT** If $u _ {t}$ is a strictly stationary and ergodic martingale difference sequence and $𝔼\left[u _ {t} u _ {t}^{\prime}\right]=\Sigma\lt\infty$, then as $n \rightarrow \infty$,

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma) .
$$

**Referenced equations:**

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \qquad (14.12)
$$

**Proof.**
**Proof of Theorem 14.11 (sketch)** By the Cramér-Wold device (Theorem 8.4 from *Probability and Statistics for Economists*) it is sufficient to establish the result for scalar $u _ {t}$. Let $\sigma^{2}=𝔼\left[u _ {t}^{2}\right]$. By a Taylor series expansion, for $x$ small $\log (1+x) \simeq x-x^{2} / 2$. Taking exponentials and rearranging we obtain the approximation

$$
    \exp (x) \simeq(1+x) \exp \left(\frac{x^{2}}{2}\right) . \qquad (14.68)
$$

Fix $\lambda$. Define

$$
    \begin{aligned}
    T _ {j} & =\prod _ {i=1}^{j}\left(1+\frac{\lambda}{\sqrt{n}} u _ {t}\right) \cr
    V _ {n} & =\frac{1}{n} \sum _ {t=1}^{n} u _ {t}^{2} .
    \end{aligned}
$$

Since $u _ {t}$ is strictly stationary and ergodic, $V _ {n} \xrightarrow{p} \sigma^{2}$ by the Ergodic Theorem (Theorem 14.9). Since $u _ {t}$ is a MDS

$$
    𝔼\left[T _ {n}\right]=1 . \qquad (14.69)
$$

To see this, define $ℱ _ {t}=\sigma\left(\ldots, u _ {t-1}, u _ {t}\right)$. Note $T _ {j}=T _ {j-1}\left(1+\frac{\lambda}{\sqrt{n}} u _ {j}\right)$. By iterated expectations

$$
    \begin{aligned}
    𝔼\left[T _ {n}\right] & =𝔼\left[𝔼\left[T _ {n} \mid ℱ _ {n-1}\right]\right] \cr
    & =𝔼\left[T _ {n-1} 𝔼\left[\left.1+\frac{\lambda}{\sqrt{n}} u _ {n} \right\rvert\thinspace ℱ _ {n-1}\right]\right] \cr
    & =𝔼\left[T _ {n-1}\right]=\cdots=𝔼\left[T _ {1}\right] \cr
    & =1 .
    \end{aligned}
$$

This is (14.69).

The moment generating function of $S _ {n}$ is

$$
    \begin{aligned}
    𝔼\left[\exp \left(\frac{\lambda}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t}\right)\right] & =𝔼\left[\prod _ {i=1}^{n} \exp \left(\frac{\lambda}{\sqrt{n}} u _ {t}\right)\right] \cr
    & \simeq 𝔼\left[\prod _ {i=1}^{n}\left[1+\frac{\lambda}{\sqrt{n}} u _ {t}\right] \exp \left(\frac{\lambda^{2}}{2 n} u _ {t}^{2}\right)\right]  \qquad (14.70)\cr
    & =𝔼\left[T _ {n} \exp \left(\frac{\lambda^{2} V _ {n}}{2}\right)\right]
    \end{aligned}
$$

$$
    \begin{aligned}
    & \simeq 𝔼\left[T _ {n} \exp \left(\frac{\lambda^{2} \sigma^{2}}{2}\right)\right]  \qquad (14.71)\cr
    & =\exp \left(\frac{\lambda^{2} \sigma^{2}}{2}\right) .
    \end{aligned}
$$

The approximation in (14.70) is (14.68). The approximation (14.71) is $V _ {n} \xrightarrow[p]{ } \sigma^{2}$. (A rigorous justification which allows this substitution in the expectation is technical.) The final equality is (14.69). This shows that the moment generating function of $S _ {n}$ is approximately that of $\mathrm{N}\left(0, \sigma^{2}\right)$, as claimed.

The assumption that $u _ {t}$ is a MDS is critical for (14.69). $T _ {n}$ is a nonlinear function of the errors $u _ {t}$ so a white noise assumption cannot be used instead. The MDS assumption is exactly the minimal condition needed to obtain (14.69). This is why the MDS assumption cannot be easily replaced by a milder assumption such as white noise.

**Note (printed slip).** In the proof sketch, the definition of $T _ {j}$ and both products in (14.70) index the product by $i=1,\ldots,j$ (or $i=1,\ldots,n$) while writing $u _ {t}$ in the factor; read $u _ {i}$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.11): Note two crucial Lean-4 points before the proof: (i) the source's heuristic Taylor expansion of the moment generating function $𝔼[\exp(\lambda' Z _ n)]$ is not a valid general proof because $𝔼[\exp(\lambda' u _ t)]$ can be $+\infty$ for every ${\lambda \ne 0}$ (e.g., i.i.d. $\text{Student-}t(3)$ errors have $𝔼[u _ t^2] \lt \infty$ yet infinite MGF); (ii) `Theorem 14.11` requires ONLY $𝔼[u _ t \mid ℱ _ {t-1}] = 0$ and finite unconditional second moment $𝔼\Vert u _ t\Vert^2 = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$—it does NOT require conditional homoskedasticity $𝔼[u _ t u _ t' \mid ℱ _ {t-1}] = \Sigma$, so ARCH/GARCH MDS processes with $𝔼[u _ t^2] \lt \infty$ are fully covered! Also, if $(ℱ _ t)$ is an arbitrary filtration to which $u _ t$ is adapted, the tower property gives $𝔼[u _ t \mid ℱ _ {t-1}^u] = 0$ for the natural filtration $ℱ _ t^u := \sigma(u _ s : s \le t)$, allowing immediate reduction to $ℱ _ t^u$ so shifts act measurably on $(u _ t) _ {t \in ℤ}$. *Complete proof* (Billingsley (1961), Brown (1971, Theorem 2), Hall and Heyde (1980, Theorem 3.2) and Hall and Heyde (1980, Corollary 3.1), Davidson (1994, Theorem 24.3)): By the Cramér-Wold device (`hansen_2022_probabilitystatistics :: Theorem 8.4`), fix $\lambda \in ℝ^m$ and set $x _ t := \lambda' u _ t$ and $\sigma^2 := \lambda'\Sigma\lambda = 𝔼[x _ 0^2] \ge 0$. If $\sigma^2 = 0$, then $x _ t = 0$ $ℙ$-a.s. for all $t$, so $n^{-1/2}\sum _ {t=1}^n x _ t = 0 \xrightarrow{d} \mathrm{N}(0, 0)$. Assume $\sigma^2 \gt 0$; normalizing by $\sigma$, we may take $\sigma^2 = 1$, where $(x _ t) _ {t \in ℤ}$ is a scalar strictly stationary, ergodic MDS with respect to $ℱ _ t^x = \sigma(x _ s : s \le t)$ (`Theorem 14.5`) and $𝔼[x _ 0^2] = 1$. Set $X _ {n t} := n^{-1/2}x _ t$ ($1 \le t \le n$) and conditional variances $v _ t^2 := 𝔼[x _ t^2 \mid ℱ _ {t-1}^x] \in L^1$. Because $(v _ t^2) _ {t \in ℤ}$ is a measurable shift-equivariant function of $(x _ s) _ {s \lt t}$, $(v _ t^2) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`) with $𝔼[v _ 0^2] = 𝔼[x _ 0^2] = 1$, so the Ergodic Theorem (`Theorem 14.9`) gives $V _ n^2 := \sum _ {t=1}^n 𝔼[X _ {nt}^2 \mid ℱ _ {t-1}^x] = \frac{1}{n}\sum _ {t=1}^n v _ t^2 \xrightarrow{p} 1$. Next, for any ${\epsilon \gt 0}$ and any fixed threshold $K \gt 0$, for all $n \ge K^2/\epsilon^2$ we have $\lbrace\vert X _ {nt}\vert \gt \epsilon\rbrace = \lbrace\vert x _ t\vert \gt \epsilon\sqrt{n}\rbrace \subseteq \lbrace\vert x _ t\vert \gt K\rbrace$, so strict stationarity gives $\sum _ {t=1}^n 𝔼[X _ {nt}^2 \mathbb{1}\lbrace\vert X _ {nt}\vert \gt \epsilon\rbrace] = 𝔼[x _ 0^2 \mathbb{1}\lbrace\vert x _ 0\vert \gt \epsilon\sqrt{n}\rbrace] \le 𝔼[x _ 0^2 \mathbb{1}\lbrace\vert x _ 0\vert \gt K\rbrace] \to 0$ as $n \to \infty$ then $K \to \infty$ by Dominated Convergence, verifying the unconditional (and by Markov's inequality, conditional) Lindeberg condition $\sum _ {t=1}^n 𝔼[X _ {nt}^2 \mathbb{1}\lbrace\vert X _ {nt}\vert \gt \epsilon\rbrace \mid ℱ _ {t-1}^x] \xrightarrow{p} 0$, as well as $\max _ {1 \le t \le n} \vert X _ {nt}\vert \xrightarrow{p} 0$. Now apply the previsible stopping-time / characteristic-function method of Brown (1971, Theorem 2) and Hall and Heyde (1980, Theorem 3.2): fix $\tau \in ℝ \setminus \lbrace0\rbrace$ and define the previsible stopping index $\nu _ n := \max\lbrace k \in \lbrace0, \dots, n\rbrace : \sum _ {t=1}^k 𝔼[X _ {nt}^2 \mid ℱ _ {t-1}^x] \le 2\rbrace$ (since $\lbrace \sum _ {t=1}^k v _ t^2/n \le 2 \rbrace \in ℱ _ {k-1}^x$, $\mathbb{1} _ {\lbrace t \le \nu _ n\rbrace}$ is $ℱ _ {t-1}^x$-measurable, and $ℙ(\nu _ n \lt n) = ℙ(V _ n^2 \gt 2) \to 0$). Replace $X _ {n t}$ by the stopped truncated array $Y _ {nt} := X _ {nt}\mathbb{1} _ {\lbrace\vert X _ {nt}\vert \le 1\rbrace}\mathbb{1} _ {\lbrace t \le \nu _ n\rbrace}$ and recentered MDS $\widetilde{Y} _ {nt} := Y _ {nt} - 𝔼[Y _ {nt} \mid ℱ _ {t-1}^x]$: by Lindeberg's condition and $ℙ(\nu _ n \lt n) \to 0$, $\sum _ {t=1}^n (X _ {nt} - \widetilde{Y} _ {nt}) \xrightarrow{p} 0$, $\widetilde{V} _ n^2 := \sum _ {t=1}^n \widetilde{\sigma} _ {nt}^2 \xrightarrow{p} 1$ (where $\widetilde{\sigma} _ {nt}^2 := 𝔼[\widetilde{Y} _ {nt}^2 \mid ℱ _ {t-1}^x]$ satisfies $\widetilde{V} _ n^2 \le 2$ everywhere and $\max _ t \widetilde{\sigma} _ {nt}^2 \xrightarrow{p} 0$), and $\vert\widetilde{Y} _ {nt}\vert \le 2$ everywhere. Using $\vert e^{i\tau u} - (1 + i\tau u - \frac{1}{2}\tau^2 u^2)\vert \le \min(\frac{1}{6}\vert\tau u\vert^3, \tau^2 u^2)$ and taking conditional expectations given $ℱ _ {t-1}^x$ yields $\big\vert 𝔼[e^{i\tau \widetilde{Y} _ {nt}} \mid ℱ _ {t-1}^x] - (1 - \frac{1}{2}\tau^2 \widetilde{\sigma} _ {nt}^2)\big\vert \le \vert\tau\vert^3 𝔼[\vert\widetilde{Y} _ {nt}\vert^3 \mid ℱ _ {t-1}^x]$; hence setting $W _ {nk} := \prod _ {t=1}^k \exp(\frac{1}{2}\tau^2 \widetilde{\sigma} _ {nt}^2) \exp(i\tau \widetilde{Y} _ {nt})$ (bounded uniformly by $\exp(\frac{1}{2}\tau^2 \widetilde{V} _ n^2) \le e^{\tau^2}$!), telescoping $𝔼[W _ {nn} - 1] = \sum _ {k=1}^n 𝔼\big[W _ {n,k-1}\big(\exp(\frac{1}{2}\tau^2 \widetilde{\sigma} _ {nk}^2)𝔼[e^{i\tau \widetilde{Y} _ {nk}} \mid ℱ _ {k-1}^x] - 1\big)\big]$ combined with $\vert e^x(1 - x) - 1\vert \le x^2 e^x$ for $x = \frac{1}{2}\tau^2 \widetilde{\sigma} _ {nk}^2 \ge 0$ and $\sum _ {k=1}^n 𝔼\vert\widetilde{Y} _ {nk}\vert^3 \to 0$ (from Lindeberg + $\vert\widetilde{Y} _ {nk}\vert \le 2$) gives $𝔼[W _ {nn}] \to 1$. Since $\exp(\frac{1}{2}\tau^2 \widetilde{V} _ n^2) \xrightarrow{p} e^{\tau^2/2}$ and is bounded by $e^{\tau^2}$, Dominated Convergence gives $𝔼\big[(e^{\tau^2 \widetilde{V} _ n^2/2} - e^{\tau^2/2})e^{i\tau \sum _ {t=1}^n \widetilde{Y} _ {nt}}\big] \to 0$, hence $𝔼[e^{i\tau \sum _ {t=1}^n \widetilde{Y} _ {nt}}] \to e^{-\tau^2/2}$; Slutsky's theorem and Lévy's continuity theorem yield $n^{-1/2}\sum _ {t=1}^n x _ t \xrightarrow{d} \mathrm{N}(0, 1)$. Without ergodicity `Theorem 14.11` fails: if $Z \sim \mathrm{U}[1, 2]$ is independent of $\varepsilon _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $u _ t = Z\varepsilon _ t$ is a strictly stationary MDS with $𝔼[u _ t^2] = 7/3 \lt \infty$, yet $n^{-1/2}\sum _ {t=1}^n u _ t \stackrel{d}{=} Z \cdot \mathrm{N}(0, 1)$ is a non-Gaussian scale mixture! The book's reference "Theorem 25.3 of Davidson (1994)" is the truncated-kernel variance estimator in the 1994 edition; the martingale difference CLT there is Davidson (1994, Theorem 24.3).

**Note.** Section 14.47 gives a heuristic moment-generating-function sketch illustrating the role of the MDS assumption; for a complete proof the text refers to Theorem 3.2 of Hall and Heyde (1980) and Theorem 25.3 of Davidson (1994). Section 14.11 CLT for Martingale Differences. Source passage: Ch_14/Ch_14.md, lines 420-424; proof lines 2301-2354; manuscript p. 457.

**Note (references).** (1) Billingsley, Patrick (1961): “The Lindeberg-Lévy theorem for martingales,” *Proceedings of the American Mathematical Society*, 12, 788-792. · [DOI 10.1090/s0002-9939-1961-0126871-x](https://doi.org/10.1090/s0002-9939-1961-0126871-x) (2) Brown, B. M. (1971). "Martingale central limit theorems." The Annals of Mathematical Statistics, 42(1), 59-66. https://doi.org/10.1214/aoms/1177693494 — full paper (Sections 1-7). (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (5) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/StationaryMDS.lean#L141-L205)
