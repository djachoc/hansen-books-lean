[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.16

**Depends on:** Procedure (10.21 bootstrap t-test), Definition 10.2

**Regime.** Under the null, common continuous limiting law in (10.30) and (10.31).

**Delivers.** Critical-value consistency and asymptotic size α.

**Statement.**
**Theorem 10.16** If (10.30) and (10.31) hold where $\xi$ is continuously distributed, then the bootstrap critical value satisfies $q _ {1-\alpha}^{\ast} \xrightarrow[p]{ } q _ {1-\alpha}$ where $q _ {1-\alpha}$ is the $1-\alpha^{th}$ quantile of $\vert\xi\vert$. The bootstrap test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt q _ {1-\alpha}^{\ast}$ " has asymptotic size $\alpha: ℙ\left[\vert T\vert\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right] \longrightarrow \alpha$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \begin{gathered}
    T \underset{d}{\longrightarrow} \xi  \qquad (10.30)
    \end{gathered}
$$

$$
    \begin{gathered}
    T^{\ast} \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.31)
    \end{gathered}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.16`): Under the hypotheses of `Theorem 10.7` ($Y _ i$ i.i.d., $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$, $g : U \to ℝ$ $C^1$ near $\mu$), one must also adjoin the **omitted non-degeneracy hypothesis $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$** (and $B = B _ n \to \infty$ for empirical $\text{quantiles/}p$-values; counterexample when $V _ \theta = 0$: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $\theta = \mu^2$, $\theta _ 0 = 0$, and $\widehat{\theta} = \bar{Y}^2$, `Theorem 10.7` holds with $\mathrm{N}(0, 0) = \delta _ 0$, yet $n(\widehat{\theta} - 0) \xrightarrow{d} \chi _ 1^2 \gt 0$ while $n(\widehat{\theta}^\ast - \widehat{\theta}) = 2(\sqrt{n}\bar{Y})\sqrt{n}(\bar{Y}^\ast - \bar{Y}) + n(\bar{Y}^\ast - \bar{Y})^2 \Rightarrow 2 Z Z^\ast + Z^{\ast2}$ has a random $\text{non-}\chi _ 1^2$ conditional law so size does not converge to $\alpha$!). Under $V _ \theta = \sigma _ \theta^2 \gt 0$ and $ℍ _ 0 : \theta = \theta _ 0$: (1) **Studentized $t$-tests:** `Theorem 6.10` / `Theorem 7.11` gives $T = (\widehat{\theta} - \theta _ 0)/s(\widehat{\theta}) \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ and `Theorem 6.7` gives $\vert T\vert \xrightarrow{d} \vert Z\vert$ (continuous CDF $2\Phi(x) - 1$ on $x \ge 0$, strictly increasing on $(0, \infty){}$), while `Result (10.19 bootstrap t-ratio normal limit)` and `Theorem 10.5` give $T^\ast \xrightarrow{d^\ast} Z$ and $\vert T^\ast\vert \xrightarrow{d^\ast} \vert Z\vert$; quantile convergence (van der Vaart (1998, Lemma 21.2)) yields $q _ \alpha^\ast \xrightarrow{p^\ast} z _ \alpha$, $q _ {1-\alpha}^\ast \xrightarrow{p^\ast} z _ {1-\alpha}$, and $\bar{q} _ {1-\alpha}^\ast \xrightarrow{p^\ast} z _ {1-\alpha/2}$, whence Slutsky gives $ℙ(T \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) \to 1 - \Phi(z _ {1-\alpha}) = \alpha$, $ℙ(T \lt q _ \alpha^\ast \mid ℍ _ 0) \to \Phi(z _ \alpha) = \alpha$, and $ℙ(\vert T\vert \gt \bar{q} _ {1-\alpha}^\ast \mid ℍ _ 0) \to ℙ(\vert Z\vert \gt z _ {1-\alpha/2}) = \alpha$ (and equivalently $ℙ(p^\ast \lt \alpha \mid ℍ _ 0) \to \alpha$ since $p^\ast = 1 - \Phi(\vert T\vert) + o _ {p^\ast}(1) \xrightarrow{d} \mathop{\mathrm{Uniform}}\nolimits(0, 1){}$). (2) **Nonstudentized tests:** Rescale both sides of the rejection event by $\sqrt{n}$: under $ℍ _ 0$, $\sqrt{n}(\widehat{\theta} - \theta _ 0) \xrightarrow{d} \sigma _ \theta Z$ (`Theorem 6.10`), while `Theorem 10.7` gives $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \sigma _ \theta Z$ and $\vert\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta})\vert \xrightarrow{d^\ast} \sigma _ \theta \vert Z\vert$; since $\sigma _ \theta \gt 0$ makes both limit CDFs continuous and strictly increasing on $ℝ$ and $(0, \infty)$ respectively, $\sqrt{n} q _ {1-\alpha}^\ast(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \sigma _ \theta z _ {1-\alpha}$, $\sqrt{n} q _ \alpha^\ast(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \sigma _ \theta z _ \alpha$, and $\sqrt{n}\bar{q} _ {1-\alpha}^\ast(\vert\widehat{\theta}^\ast - \widehat{\theta}\vert) \xrightarrow{p^\ast} \sigma _ \theta z _ {1-\alpha/2}$, so Slutsky gives $ℙ(\widehat{\theta} - \theta _ 0 \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) = ℙ(\sqrt{n}(\widehat{\theta} - \theta _ 0) \gt \sqrt{n}q _ {1-\alpha}^\ast \mid ℍ _ 0) \to ℙ(\sigma _ \theta Z \gt \sigma _ \theta z _ {1-\alpha}) = \alpha$ and $ℙ(\vert\widehat{\theta} - \theta _ 0\vert \gt \bar{q} _ {1-\alpha}^\ast \mid ℍ _ 0) \to ℙ(\sigma _ \theta \vert Z\vert \gt \sigma _ \theta z _ {1-\alpha/2}) = \alpha$.

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1199-1199; manuscript p. 287.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L2271-L2306). Also: [`theorem_10_16_size`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L2308-L2411)
