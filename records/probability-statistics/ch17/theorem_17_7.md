[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.7

**Depends on:** Definition (17.3 kernel density estimator), Theorem 17.1, Theorem 17.2, Condition (17.16 bounded kernel support), Theorem 9.1

**Regime.** i.i.d. observations, locally continuous second derivative, nh tending to infinity and $h=O(n^{-1/5})$, with a normalized kernel. Section 17.16 uses bounded kernel support for the formal arguments. inherited: Definition 17.2, Condition (17.16 bounded kernel support).

**Delivers.** Pointwise asymptotic normality after centering by the leading smoothing bias, with variance f(x)R_K at the √(nh) scale.

**Statement.**
**Theorem 17.7** If $f^{\prime \prime}(x)$ is continuous in $𝒩$, then as $n h \rightarrow \infty$ such that $h=O\left(n^{-1 / 5}\right)$

$$
    \sqrt{n h}\left(\widehat{f}(x)-f(x)-\frac{1}{2} f^{\prime \prime}(x) h^{2}\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, f(x) R _ {K}\right) .
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) . \qquad (17.5)
$$

**Proof.**
Define

$$
    Y _ {n i}=h^{-1 / 2}\left(K\left(\frac{X _ {i}-x}{h}\right)-𝔼\left[K\left(\frac{X _ {i}-x}{h}\right)\right]\right)
$$

so that

$$
    \sqrt{n h}(\widehat{f}(x)-𝔼[\widehat{f}(x)])=\sqrt{n} \bar{Y} _ {n} .
$$

We verify the conditions for the Lindeberg CLT (Theorem 9.1). It is necessary to verify the Lindeberg condition as Lyapunov's condition fails.

In the notation of Theorem 9.1, $\bar{\sigma} _ {n}^{2}=\mathop{\mathrm{var}}\nolimits\left[\sqrt{n} \bar{Y} _ {n}\right] \rightarrow R _ {K} f(x)$ as $h \rightarrow 0$. Notice that since the kernel function is positive and finite, $0 \leq K(u) \leq \bar{K}$, say, then $Y _ {n i}^{2} \leq h^{-1} \bar{K}^{2}$. Fix ${\epsilon\gt0}$. Then

$$
    \lim _ {n \rightarrow \infty} 𝔼\left[Y _ {n i}^{2} \mathbb{1}\left\lbrace Y _ {n i}^{2}\gt\epsilon n\right\rbrace\right] \leq \lim _ {n \rightarrow \infty} 𝔼\left[Y _ {n i}^{2} \mathbb{1}\left\lbrace\bar{K}^{2} / \epsilon\gt n h\right\rbrace\right]=0
$$

the final equality since $n h\gt\bar{K}^{2} / \epsilon$ for sufficiently large $n$. This establishes the Lindeberg condition (9.1). The Lindeberg CLT (Theorem 9.1) shows that

$$
    \sqrt{n h}(\widehat{f}(x)-𝔼[\widehat{f}(x)])=\sqrt{n} \bar{Y} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, f(x) R _ {K}\right) .
$$

Equation (17.5) established

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) .
$$

Since $h=O\left(h^{-1 / 5}\right)$

$$
    \begin{aligned}
    \sqrt{n h}\left(\widehat{f}(x)-f(x)-\frac{1}{2} f^{\prime \prime}(x) h^{2}\right) & =\sqrt{n h}(\widehat{f}(x)-𝔼[\widehat{f}(x)])+o(1) \cr
    & \xrightarrow[d]{ } \mathrm{N}\left(0, f(x) R _ {K}\right) .
    \end{aligned}
$$

This completes the proof.

**Note (printed slip).** The centered CLT display drops the index n from the row mean previously written with subscript n.

**Note (printed slip).** Near the end of the proof, the text prints $h=O(h^{-1/5})$; read $h=O(n^{-1/5})$, matching the theorem's bandwidth hypothesis.

**Note (addendum).** The proof says Lyapunov’s condition fails. At points with positive limiting variance, the proof’s uniform bound on each centered summand divided by √n tends to zero, which also implies the normalized Lyapunov condition of Section 9.2.

**Note (addendum).** Mathematical completion: Assumes i.i.d. observations $X _ 1, \dots, X _ n$ with density $f$ twice continuously differentiable on an open neighborhood $𝒩$ of $x$, a normalized second-order kernel $K$ satisfying `Definition 17.1` and `Definition 17.2`, either `Condition (17.16 bounded kernel support)`, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$, and a sequence $h = h _ n \gt 0$ with $n h _ n \to \infty$ and $h _ n = O(n^{-1/5})$ (which implies $h _ n \to 0$ and $n h _ n^5 = O(1)$; note the typo $h = O(h^{-1/5})$ near the end of the printed proof means $h = O(n^{-1/5})$, and compare Parzen (1962, Theorem 2A), Li and Racine (2007, Theorem 1.3), and companion `hansen_2022_econometrics :: Theorem 19.9`). Three mathematical points in the Section 17.16 proof require care: (1) *Positivity* $f(x) \gt 0$ *vs.* $f(x) = 0$: `Theorem 9.1` requires $\bar{\sigma} _ n^2 \gt 0$ (and studentization by $(f(x)R _ K)^{1/2}$ requires $f(x) \gt 0$). When $f(x) = 0$, `Theorem 9.1` cannot be invoked ($\bar{\sigma} _ n^2$ can vanish identically for compactly supported $K$), but `Theorem 17.2` directly gives $\mathop{\mathrm{var}}\nolimits[\sqrt{nh}(\widehat{f}(x) - 𝔼[\widehat{f}(x)])] = f(x)R _ K + o(1) = o(1)$, so `Theorem 7.2` and `Result (8.2 convergence to a constant)` yield $\sqrt{nh}(\widehat{f}(x) - 𝔼[\widehat{f}(x)]) \xrightarrow{p} 0$ (the degenerate $\mathrm{N}(0, 0)$ point mass $\delta _ 0$ under `Definition 5.5`). (2) *Exact Lindeberg threshold and why Lyapunov's condition actually holds when* $f(x) \gt 0$: Setting $X _ {n i} = Y _ {n i}$ in `Theorem 9.1` gives $\bar{\sigma} _ n^2 = n\mathop{\mathrm{var}}\nolimits[Y _ {n1}] = n(f(x)R _ K + o(1)) \gt 0$ for large $n$, so `Definition (9.2 Lindeberg's condition)` (9.1) actually reads $\frac{1}{\mathop{\mathrm{var}}\nolimits[Y _ {n1}]}𝔼\negthinspace\left[Y _ {n1}^2\mathbb{1}\lbrace Y _ {n1}^2 \gt \epsilon n\mathop{\mathrm{var}}\nolimits[Y _ {n1}]\rbrace\right] \to 0$ (the printed display omits $\mathop{\mathrm{var}}\nolimits[Y _ {n1}]$ in both places); since $0 \le K \le \bar{K}$ implies $\vert K(U) - 𝔼[K(U)]\vert \le \bar{K}$ and $Y _ {n1}^2 \le h^{-1}\bar{K}^2$, for large $n$ we have $\epsilon n\mathop{\mathrm{var}}\nolimits[Y _ {n1}] \ge \frac{1}{2}\epsilon f(x)R _ K n \gt h^{-1}\bar{K}^2$ (as $nh \to \infty$), making the indicator identically zero, so $\frac{\sqrt{n}\bar{Y} _ n}{(\mathop{\mathrm{var}}\nolimits[Y _ {n1}])^{1/2}} \xrightarrow{d} \mathrm{N}(0, 1)$ by `Theorem 9.1` and $\sqrt{n}\bar{Y} _ n \xrightarrow{d} \mathrm{N}(0, f(x)R _ K)$ by `Theorem 8.7` (Slutsky's theorem). Moreover, the proof's claim that \"Lyapunov's condition fails\" conflates the unnormalized uniform bound $\sup _ {n,i}𝔼\vert Y _ {ni}\vert^{2+\delta} \lt \infty$ of `Result (9.2 moment and variance bounds imply Lyapunov's condition)` with the actual normalized Lyapunov ratio of `Definition (9.2 Lyapunov's condition)` and Li and Racine (2007, Lemma A.5): while $𝔼\vert Y _ {n1}\vert^{2+\delta} = h^{-\delta/2}(f(x)\int _ {-\infty}^\infty K(u)^{2+\delta}\thinspace du + o(1)) \to \infty$, the normalized Lyapunov ratio equals $\frac{n𝔼\vert Y _ {n1}\vert^{2+\delta}}{(n\mathop{\mathrm{var}}\nolimits[Y _ {n1}])^{1+\delta/2}} = O((nh)^{-\delta/2}) \to 0$ for every ${\delta \gt 0}$ whenever $f(x) \gt 0$, proving the CLT directly by `Result (9.2 Lyapunov condition implies the CLT)` and Li and Racine (2007, Theorem 1.3) even for unbounded kernels! (3) *Bias remainder and optimal-rate non-central limit*: From (17.5), $\sqrt{nh}(𝔼[\widehat{f}(x)] - f(x) - \frac{1}{2}f''(x)h^2) = \sqrt{nh}\cdot o(h^2) = (nh^5)^{1/2}o(1) = o(1)$ since $n h^5 = O(1)$, so `Theorem 8.7` concludes (and when $h _ n = c n^{-1/5}$ as in (17.11), $n^{2/5}(\widehat{f}(x) - f(x)) \xrightarrow{d} \mathrm{N}\negthinspace\left(\frac{1}{2}c^2 f''(x),\thinspace c^{-1}f(x)R _ K\right){}$).

**Note.** Here script N denotes a neighborhood of x (introduced in Section 17.4), and Theorem 17.2 defines kernel roughness. Section 17.14 Asymptotic Distribution. Source passage: Ch_17/Ch_17.md, lines 562-566; proof lines 682-723; manuscript p. 351.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L934-L1174). Also: [`theorem_17_7_unnormalized`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L441-L599), [`theorem_17_7_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1290-L1310), [`theorem_17_7`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L127-L367)
