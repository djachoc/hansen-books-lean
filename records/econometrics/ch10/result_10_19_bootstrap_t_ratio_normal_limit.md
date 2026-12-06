[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.19 bootstrap t-ratio normal limit)

**Depends on:** Definition (10.19 bootstrap t-ratio), Theorem 10.7, Theorem 10.8, Theorem 6.10

**Regime.** i.i.d. smooth-function model with plug-in standard errors; inherited: Theorems 6.10, 10.7 and 10.8.

**Delivers.** Original and bootstrap studentized roots have the same standard normal limit.

**Statement.**
This shows that the sample and bootstrap t-ratios have the same asymptotic distribution.

**Proof.**
First, consider the smooth function model, where $\widehat{\theta}=g(\widehat{\mu})$ and $s(\widehat{\theta})=\sqrt{\frac{1}{n} \widehat{𝑮}^{\prime} \widehat{𝑽} \widehat{𝑮}}$ with bootstrap analogs $\widehat{\theta}^{\ast}=g\left(\widehat{\mu}^{\ast}\right)$ and $s\left(\widehat{\theta}^{\ast}\right)=\sqrt{\frac{1}{n} \widehat{𝑮}^{\ast \prime} \widehat{𝑽}^{\ast} \widehat{𝑮}^{\ast}}$. From Theorems 6.10, 10.7, and 10.8

$$
    T=\frac{\sqrt{n}(\widehat{\theta}-\theta)}{\sqrt{\widehat{𝑮}^{\prime} \widehat{𝑽} \widehat{𝑮}}} \underset{d}{\longrightarrow} Z
$$

and

$$
    T^{\ast}=\frac{\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)}{\sqrt{\widehat{𝑮}^{\ast \prime} \widehat{𝑽}^{\ast} \widehat{𝑮}^{\ast}}} \underset{d^{\ast}}{\longrightarrow} Z
$$

where $Z \sim \mathrm{\nobreakspace N}(0,1)$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.19 bootstrap t-ratio normal limit)`): In the scalar smooth function model ($k = 1$) under the hypotheses of `Theorem 10.7` ($𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$, $g$ $C^1$ on an open neighborhood of $\mu$) **together with the non-degeneracy condition $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$**, `Theorem 10.7` gives $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \mathrm{N}(0, V _ \theta)$ and `Theorem 10.8` gives $\widehat{V} _ \theta^\ast \xrightarrow{p^\ast} V _ \theta \gt 0$. Since $v \mapsto v^{-1/2}$ is continuous on $(0, \infty)$ and $V _ \theta \in (0, \infty)$, `Theorem 10.3` yields $(\widehat{V} _ \theta^\ast)^{-1/2} \xrightarrow{p^\ast} V _ \theta^{-1/2}$ (with $ℙ^\ast(\widehat{V} _ \theta^\ast \gt 0) \xrightarrow{p} 1$); applying Bootstrap Slutsky (`Definition 10.2`) to $T^\ast = (\widehat{V} _ \theta^\ast)^{-1/2}\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta})$ (up to $o _ {p^\ast}(1)$ on $\lbrace\widehat{V} _ \theta^\ast = 0\rbrace$) proves $T^\ast \xrightarrow{d^\ast} V _ \theta^{-1/2}\mathrm{N}(0, V _ \theta) \stackrel{d}{=} \mathrm{N}(0, 1)$, and uniform convergence $\sup _ {x \in ℝ} \vert ℙ^\ast(T^\ast \le x) - \Phi(x)\vert \xrightarrow{p} 0$ follows by Bootstrap Pólya (`Definition 10.2`). Dropping $V _ \theta \gt 0$ falsifies the normal limit: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ and $g(y) = y^2$ at $\mu = 0$ ($G = 2\mu = 0$, $V _ \theta = 0$), then $\sqrt{n} g'(\bar{Y}) = 2\sqrt{n}\bar{Y} \xrightarrow{d} 2Z$ so $T^\ast = \frac{n((\bar{Y}^\ast)^2 - \bar{Y}^2)}{2\vert\sqrt{n}\bar{Y}^\ast\vert\widehat{\sigma}^\ast} \Rightarrow \frac{2 Z Z^\ast + Z^{\ast2}}{2\vert Z + Z^\ast\vert} \neq \mathrm{N}(0, 1)$.

**Note.** The argument is in the running text on working-copy lines 1057–1069. Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1070-1070; proof lines 1057-1069; manuscript p. 284.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1405-L1494)
