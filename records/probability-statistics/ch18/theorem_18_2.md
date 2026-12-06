[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Theorem 18.2

**Depends on:** Definition (18.2 sample average function), Definition (18.4 Lr and Lr(Q) function norms), Definition 18.2, Definition 18.3, Definition (18.4 bracket and bracket cover), Definition 18.4, Definition 18.5, Theorem 7.4, Theorem 1.2, Theorem A.26

**Regime.** i.i.d. observations X_i; integrable envelope E[G(X)] < inf; finite L_1 bracketing numbers, finite L_1 uniform covering numbers, or a.s. continuity in theta on compact Theta

**Delivers.** uniform law of large numbers (uniform convergence in probability of bar{g}\_n(theta) to g(theta) over Theta)

**Statement.**
**Theorem 18.2 ULLN**. $\bar{g} _ {n}(\theta)$ satisfies the ULLN over $\Theta$ if

1. $X _ {i}$ are i.i.d.

2. $𝔼[G(X)]\lt\infty$.

3. Either

    (a) For all $\epsilon\gt0, N _ {[]}\left(\epsilon, L _ {1}\right)\lt\infty$,

    (b) For all $\epsilon\gt0, N _ {1}(\epsilon)\lt\infty$, or

    (c) With probability one, $g(X, \theta)$ is continuous in $\theta$, and $\Theta$ is compact.

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Proof.**
**Proof of Theorem 18.2 under Bracketing**. Fix ${\epsilon\gt0}$ and ${\eta\gt0}$. Let $\left[\ell _ {j}, u _ {j}\right], j=1, \ldots, N=N _ {[]}\left(\epsilon, L _ {1}\right)$ be a set of $\epsilon\text{-}L _ {1}$-brackets which cover $\Theta$. By construction, $\left\vert u _ {j}(X)\right\vert \leq G(X)$ and $\left\vert\ell _ {j}(X)\right\vert \leq G(X)$ so they have finite expectation. By assumption, $N\lt\infty$, and

$$
    𝔼\left[u _ {j}(X)\right]-𝔼\left[\ell _ {j}(X)\right]=\left\Vert u _ {j}(X)-\ell _ {j}(X)\right\Vert _ {1} \leq \epsilon . \qquad (18.8)
$$

The WLLN implies that their sample averages converge in probability to their expectations, which means that for $n$ sufficiently large

$$
    ℙ\left[\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2 N} \qquad (18.9)
$$

and

$$
    ℙ\left[\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2 N} .
$$

Boole's Inequality (Theorem 1.2.6) and (18.9) imply

$$
    \begin{aligned}
    ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] & =ℙ\left[\bigcup _ {j=1}^{N}\left\lbrace\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right\rbrace\right] \cr
    & \leq \sum _ {j=1}^{N} ℙ\left[\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2} \qquad (18.10)
    \end{aligned}
$$

and similarly

$$
    ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2} . \qquad (18.11)
$$

Take any $\theta \in \Theta$ and its bracket $\left[\ell _ {j}, u _ {j}\right]$. Since $\ell _ {j} \leq g \leq u _ {j}$,

$$
    \frac{1}{n} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼[g(X, \theta)]\right) \leq \frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right) \leq \frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)+\epsilon
$$

where the second inequality is (18.8). Similarly

$$
    \frac{1}{n} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼[g(X, \theta)]\right) \geq \frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right) \leq \frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)-\epsilon .
$$

Together this implies that

$$
    \sup _ {\theta \in \Theta}\left\Vert\bar{g} _ {n}(\theta)-g(\theta)\right\Vert \leq \max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert+\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert+\epsilon .
$$

Combined with (18.10)-(18.11) we deduce that

$$
    \begin{aligned}
    ℙ\left[\sup _ {\theta \in \Theta}\left\Vert\bar{g} _ {n}(\theta)-g(\theta)\right\Vert\gt3 \epsilon\right] & \leq ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \cr
    & +ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \eta .
    \end{aligned}
$$

Since $\epsilon$ and $\eta$ are arbitrary this completes the proof. $\blacksquare$

**Proof of Theorem 18.2 under Continuity.** Fix ${\epsilon\gt0}$ and ${\eta\gt0}$. For a given $\theta _ {j}$ let $B _ {j}(\delta)$ be a ball of radius $\delta / 2$ about $\theta _ {j}$. Set $u _ {j}(x, \delta)=\sup _ {\theta \in B _ {j}(\delta)} g(x, \theta)$ and $\ell _ {j}(x, \delta)=\inf _ {\theta \in B _ {j}(\delta)} g(x, \theta)$. By construction, $\left[\ell _ {j}, u _ {j}\right]$ is bracket including all $g(x, \theta)$ for $\theta \in B _ {j}(\delta)$. Since $g(X, \theta)$ is continuous in $\theta$ with probability one, $u _ {j}(X, \delta)-$ $\ell _ {j}(X, \delta) \rightarrow 0$ as ${\epsilon \rightarrow 0}$ with probability one. Since

$$
    𝔼\left\vert u _ {j}(X, \delta)-\ell _ {j}(X, \delta)\right\vert \leq 2 𝔼[G(X)]\lt\infty,
$$

by dominated convergence (Theorem A.26), $𝔼\left\vert u _ {j}(X, \delta)-\ell _ {j}(X, \delta)\right\vert \rightarrow 0$ as ${\delta \rightarrow 0}$. Thus for $\delta$ sufficiently small, $𝔼\left\vert u _ {j}(X, \delta)-\ell _ {j}(X, \delta)\right\vert \leq \epsilon$, so $\left[\ell _ {j}, u _ {j}\right]$ is an $\epsilon\text{-}L _ {1}$-bracket. The collection of all such $\epsilon\text{-}L _ {1}$-brackets $\left[\ell _ {j}, u _ {j}\right]$ covers $\Theta$. Since $\Theta$ is compact there exists a finite cover. Thus $N _ {[]}\left(\epsilon, L _ {1}\right)\lt\infty$. The conditions of Theorem 18.2 under bracketing are satisfied which states that $\bar{g} _ {n}(\theta)$ satisfies the ULLN over $\Theta$.

**Note (printed slip).** In the proof under bracketing, displays (18.10), (18.11), and the two concluding displays print $\max _ {1 \leq j \leq n}$ where the maximum is over the $N$ brackets; read $\max _ {1 \leq j \leq N}$.

**Note (printed slip).** In the proof under bracketing, the lower-bound display for $\frac{1}{n} \sum _ {i=1}^{n} (g(X _ {i}, \theta) - 𝔼[g(X, \theta)])$ prints $\leq$ as its second inequality sign; read $\geq$.

**Note (printed slip).** In the proof under continuity, the almost-sure convergence $u _ {j}(X, \delta) - \ell _ {j}(X, \delta) \rightarrow 0$ prints 'as ${\epsilon \rightarrow 0}$'; read 'as ${\delta \rightarrow 0}$'.

**Note (addendum).** Mathematical completion: (1) *Necessity of hypotheses and printed cross-references*: Omitting condition 2 fails even on a singleton $\Theta = \lbrace0\rbrace$ with $g(x, 0) = x$ and $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$. In part (c), omitting compactness of $\Theta$ fails for $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}(1, 2)$, $\Theta = ℝ$, and $g(x, \theta) = \cos(\theta x)$ ($\vert g\vert \le 1$, smooth in $\theta$), while omitting a.s. continuity on compact $\Theta = [0, 1]$ fails for $g(x, \theta) = \cos(x/\theta)\mathbb{1}\lbrace\theta \gt 0\rbrace$ ($\vert g\vert \le 1$, discontinuous only at $\theta = 0$): in both cases Dirichlet's simultaneous approximation theorem yields arbitrarily large $t \gt 20$ ($\theta = t$ or $\theta = 1/t$) with $\cos(t X _ {i}) \ge \cos(2\pi/7) \gt 0.62$ for all $1 \le i \le n$ while $\vert g(\theta)\vert \le 2/t \lt 0.1$, forcing $\sup _ {\theta \in \Theta}\vert\bar{g} _ {n}(\theta) - g(\theta)\vert \gt 1/2$ for every $n$. Note also that the commentary's citation 'Theorem 9.13 of van der Vaart (1998)' for case (b) is a misprint for van der Vaart (1998, Theorem 19.13) (and the intuition paragraph swaps parts (a) and (b) when describing balls vs. brackets). (2) *Completing the printed proofs of parts (a) and (c)* (compare van der Vaart (1998, Theorem 19.4), van der Vaart (1998, Example 19.8), van der Vaart and Wellner (2023, Theorem 2.4.1), and Kosorok (2008, Theorem 2.2)): For vector-valued $g = (g^{(1)}, \dots, g^{(d)})^{\prime} \in ℝ^{d}$, apply the scalar argument to each coordinate using $\Vert\bar{g} _ {n}(\theta) - g(\theta)\Vert \le \sum _ {m=1}^{d}\vert\bar{g} _ {n}^{(m)}(\theta) - g^{(m)}(\theta)\vert$. In part (a) (where $\max _ {1 \le j \le n}$ in (18.10)-(18.11) and below should read $\max _ {1 \le j \le N}$ and the second $\le$ in the lower-bracket display should read $\ge$), $\vert u _ {j}(X)\vert, \vert\ell _ {j}(X)\vert \le G(X)$ holds after replacing each bracket $[\ell _ {j}, u _ {j}]$ with $[\max(\ell _ {j}, -G), \min(u _ {j}, G)]$, and the finite-maximum right-hand side is $ℱ$-measurable, yielding convergence in outer probability $ℙ^{\ast}$ without extra separability. In part (c) (where $\text{'}{\epsilon \to 0}$' in the proof should read $\text{'}{\delta \to 0}$'), open balls $B(\theta _ {0}, \delta(\theta _ {0})/2)$ with center-dependent radii $\delta(\theta _ {0}) \gt 0$ extract a finite subcover of compact $\Theta \subset ℝ^{k}$; only $\text{pointwise-in-}\theta$ a.s. continuity ($ℙ(g(X _ {1}, \cdot) \text{ is continuous at } \theta _ {0}) = 1$ for each fixed $\theta _ {0} \in \Theta$, plus separability of $g(x, \cdot)$ so $u _ {j}(\cdot, \delta)$ and $\ell _ {j}(\cdot, \delta)$ equal countable suprema/infima over $B(\theta _ {0}, \delta/2) \cap \Theta _ {0}$ and are measurable) is needed for $u _ {j}(X _ {1}, \delta) - \ell _ {j}(X _ {1}, \delta) \to 0$ a.s. as ${\delta \downarrow 0}$; this is the engine behind the M-estimator and quantile regression ULLNs in `hansen_2022_econometrics :: Theorem 22.2` and `hansen_2022_econometrics :: Theorem 24.3`. (3) *Complete proof of omitted part (b)* (assuming pointwise separability / $P$-measurability; see van der Vaart (1998, Theorem 19.13), van der Vaart and Wellner (2023, Theorem 2.4.3), and Kosorok (2008, Theorem 8.14)): Fix ${\epsilon \gt 0}$; for $g \in ℝ^{d}$, reduce to scalar coordinates $g^{(m)}$ ($1 \le m \le d$), noting $\vert g^{(m)}(x, \theta _ {1}) - g^{(m)}(x, \theta _ {2})\vert \le \Vert g(x, \theta _ {1}) - g(x, \theta _ {2})\Vert$ so any $\epsilon$-ball for $g$ covers each $g^{(m)}$ under envelope $G$. Using Theorem A.26 and $𝔼[G(X _ {1})] \lt \infty$, choose $M \ge 1$ with $𝔼[G(X _ {1})\mathbb{1}\lbrace G(X _ {1}) \gt M\rbrace] \le \epsilon$, and split $g^{(m)} = g _ {M}^{(m)} + r _ {M}^{(m)}$ where $g _ {M}^{(m)}(x, \theta) := g^{(m)}(x, \theta)\mathbb{1}\lbrace G(x) \le M\rbrace$ has bounded envelope $G _ {M} = G\mathbb{1}\lbrace G \le M\rbrace \le M$. By Theorem 7.4, $\sup _ {\theta \in \Theta}\vert\bar{r} _ {M, n}^{(m)}(\theta) - 𝔼[r _ {M}^{(m)}(X _ {1}, \theta)]\vert \le \frac{1}{n}\sum _ {i=1}^{n}G(X _ {i})\mathbb{1}\lbrace G(X _ {i}) \gt M\rbrace + \epsilon \xrightarrow{p} 𝔼[G(X _ {1})\mathbb{1}\lbrace G(X _ {1}) \gt M\rbrace] + \epsilon \le 2\epsilon$. For any $Q$ with $\Vert G _ {M}\Vert _ {Q, 1} \gt 0$, conditioning $Q$ on $\lbrace G \le M\rbrace$ defines $\tilde{Q}(A) := Q(A \cap \lbrace G \le M\rbrace)/Q(G \le M)$ with $\Vert g _ {M}^{(m)}(\cdot, \theta _ {1}) - g _ {M}^{(m)}(\cdot, \theta _ {2})\Vert _ {Q, 1}/\Vert G _ {M}\Vert _ {Q, 1} \le d _ {\tilde{Q}, 1}(\theta _ {1}, \theta _ {2})/\Vert G\Vert _ {\tilde{Q}, 1}$, so $N _ {1}^{(g _ {M}^{(m)})}(\delta) \le N _ {1}(\delta) \lt \infty$. Introducing i.i.d. Rademacher signs $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ (`hansen_2022_econometrics :: Definition (B.4 Rademacher random variable)`) independent of $X _ {1}, \dots, X _ {n}$, symmetrization (Boucheron, Lugosi, and Massart (2013, Lemma 11.4), van der Vaart and Wellner (2023, Lemma 2.3.1), Kosorok (2008, Theorem 8.8), and `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`) gives $𝔼[\sup _ {\theta \in \Theta}\vert\bar{g} _ {M, n}^{(m)}(\theta) - 𝔼[g _ {M}^{(m)}(X _ {1}, \theta)]\vert] \le 2𝔼 _ {X}𝔼 _ {\varepsilon}[\sup _ {\theta \in \Theta}\vert\frac{1}{n}\sum _ {i=1}^{n}\varepsilon _ {i}g _ {M}^{(m)}(X _ {i}, \theta)\vert]$. Conditional on $X _ {1}, \dots, X _ {n}$ with empirical law $ℙ _ {n}$, if $\Vert G _ {M}\Vert _ {ℙ _ {n}, 1} \gt 0$, covering $\Theta$ at scale $\delta = \epsilon/M$ yields $K \le N _ {1}(\epsilon/M) \lt \infty$ centers $\theta _ {1}, \dots, \theta _ {K}$ with $L _ {1}(ℙ _ {n})$-radius $\delta\Vert G _ {M}\Vert _ {ℙ _ {n}, 1} \le \epsilon$; applying the maximal Khintchine inequality (`hansen_2022_econometrics :: Result (Maximal Khintchine Inequality B.46)` and Boucheron, Lugosi, and Massart (2013, Theorem 2.5)) to the $K$ centers bounded by $M$ gives $𝔼 _ {\varepsilon}[\sup _ {\theta \in \Theta}\vert\frac{1}{n}\sum _ {i=1}^{n}\varepsilon _ {i}g _ {M}^{(m)}(X _ {i}, \theta)\vert] \le \epsilon + M\sqrt{2\log(2K)/n} \le \epsilon + M\sqrt{2\log(2N _ {1}(\epsilon/M))/n} \to \epsilon$ as $n \to \infty$, and Markov's inequality completes the proof since ${\epsilon \gt 0}$ is arbitrary.

**Note.** Section 18.9 proves part (a) (under bracketing) and part (c) (under continuity, for scalar-valued g); part (b) (under uniform covering numbers) is not proved in the text, which refers after the statement to Theorem 9.13 of van der Vaart (1998) [a printed slip for Theorem 19.13 of van der Vaart (1998)]. Section 18.5 Uniform Law of Large Numbers. Source passage: Ch_18/Ch_18.md, lines 170-182; proof lines 423-483, 485-491; manuscript p. 362-363.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (4) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1003-L1219). Also: [`hasFiniteBracketingCover_L1_of_compact_continuousAt`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1221-L1364), [`theorem_18_2_scalar_continuousAt`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1366-L1413), [`theorem_18_2_continuousAt`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1415-L1472), [`theorem_18_2_scalar`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L893-L997)
