[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.4

**Depends on:** Definition 10.2, Result (10.10 conditional moments of a bootstrap draw), Definition (10.11 bootstrap sample mean), Theorem 10.20, Theorem 6.4

**Regime.** i.i.d. observations, finite second moment and positive definite covariance.

**Delivers.** Conditional normal limit of the centered and scaled bootstrap mean.

**Statement.**
**Theorem 10.4 Bootstrap CLT.** If $Y _ {i}$ are i.i.d., $𝔼\Vert Y\Vert^{2}\lt\infty$, and $\Sigma=\mathop{\mathrm{var}}\nolimits[Y]\gt0$, then as $n \rightarrow \infty, \sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right) \xrightarrow[d^{\ast}]{ } \mathrm{N}(0, \Sigma)$.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert Y _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (6.2)
$$

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    \left(𝔼\Vert X\Vert^{r}\right)^{1 / r} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p} . \qquad (\text{B.35})
$$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (\text{B.6})
$$

$$
    𝔼^{\ast}\left[Y^{\ast}\right]=\sum _ {i=1}^{n} Y _ {i} ℙ^{\ast}\left[Y^{\ast}=Y _ {i}\right]=\sum _ {i=1}^{n} Y _ {i} \frac{1}{n}=\bar{Y} \qquad (10.10)
$$

**Proof.**
We verify conditions for the multivariate Lindeberg CLT (Theorem 6.4). (We cannot use the Lindeberg-Lévy CLT because the conditional distribution depends on $n$.) Conditional on $F _ {n}$, the bootstrap draws $Y _ {i}^{\ast}-\bar{Y}$ are i.i.d. with mean 0 and covariance matrix $\widehat{\Sigma}$. Set $\nu _ {n}^{2}=\lambda _ {\text {min }}(\widehat{\Sigma})$. Note that by the WLLN, $\nu _ {n}^{2} \xrightarrow[p]{ } \nu^{2}=\lambda _ {\text {min }}(\Sigma)\gt0$. Thus for $n$ sufficiently large, $\nu _ {n}^{2}\gt0$ with high probability. Fix ${\epsilon\gt0}$. Equation (6.2) equals

$$
    \begin{aligned}
    \frac{1}{n \nu _ {n}^{2}} \sum _ {i=1}^{n} 𝔼^{\ast}\left[\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \geq \epsilon n \nu _ {n}^{2}\right\rbrace\right] & =\frac{1}{\nu _ {n}^{2}} 𝔼^{\ast}\left[\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{2} \geq \epsilon n \nu _ {n}^{2}\right\rbrace\right] \cr
    & \leq \frac{1}{\epsilon n \nu _ {n}^{4}} 𝔼^{\ast}\left\Vert Y _ {i}^{\ast}-\bar{Y}\right\Vert^{4} \cr
    & \leq \frac{2^{4}}{\epsilon n \nu _ {n}^{4}} 𝔼^{\ast}\left\Vert Y _ {i}^{\ast}\right\Vert^{4} \cr
    & =\frac{2^{4}}{\epsilon n^{2} \nu _ {n}^{4}} \sum _ {i=1}^{n}\left\Vert Y _ {i}\right\Vert^{4} \cr
    & \xrightarrow[p]{ } 0 .
    \end{aligned}
$$

The second inequality uses Minkowski's inequality (B.34), Liapunov's inequality (B.35), and the $c _ {r}$ inequality (B.6). The following equality is $𝔼^{\ast}\left\Vert Y _ {i}^{\ast}\right\Vert^{4}=n^{-1} \sum _ {i=1}^{n}\left\Vert Y _ {i}\right\Vert^{4}$, which is similar to (10.10). The final convergence holds by the Marcinkiewicz WLLN (Theorem 10.20) with $r=2$ and $u _ {i}=\left\Vert Y _ {i}\right\Vert^{2}$. The conditions for Theorem 6.4 hold and we conclude

$$
    \widehat{\Sigma}^{-1 / 2} \sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑰) .
$$

Since $\widehat{\Sigma} \underset{p^{\ast}}{\longrightarrow} \Sigma$ we deduce that $\sqrt{n}\left(\bar{Y}^{\ast}-\bar{Y}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)$ as claimed.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.4`): three points complete the printed proof for Lean 4 (Bickel and Freedman (1981, Theorem 2.1); Singh (1981, Theorem 1.1); van der Vaart (1998, Theorem 23.4)): (1) **Passing from $\xrightarrow{p}$ in the Lindeberg display of the printed proof (condition (6.2)) and singular ${\Sigma \ge 0}$:** The printed proof assumes ${\Sigma \gt 0}$ so $\widehat{\Sigma}^{-1/2}$ exists w.p.a. ${1}$, and shows the conditional Lindeberg integral $L _ n^\ast(\epsilon) = 𝔼^\ast[\Vert\xi _ {ni}^\ast\Vert^2 \mathbb{1}\lbrace\Vert\xi _ {ni}^\ast\Vert \gt \epsilon\rbrace] \xrightarrow{p} 0$ for each fixed ${\epsilon \gt 0}$; to apply the deterministic-sequence `Theorem 6.4`, take any subsequence $\lbrace n'\rbrace$, diagonalize over rational $\epsilon \in ℚ _ {\gt0}$ and $\widehat{\Sigma} _ {n'} \xrightarrow{p} \Sigma$ to extract $\lbrace n''\rbrace$ along which $\widehat{\Sigma} _ {n''}(\omega) \to \Sigma$ and $L _ {n''}^\ast(\epsilon)(\omega) \to 0$ (${\forall \epsilon \gt 0}$) for $ℙ$-a.e. $\omega$, apply `Theorem 6.4` and Slutsky conditionally at each such $\omega$, and invoke the subsequence characterization of `Definition 10.2`. For general positive semidefinite (possibly singular) ${\Sigma \ge 0}$, fix any $t \in ℝ^m$: if $t'\Sigma t = 0$, then $t'(Y _ i - \mu) = 0$ a.s., so $t'\sqrt{n}(\bar{Y}^\ast - \bar{Y}) = 0$ $\text{a.s.-}ℙ \otimes ℙ^\ast$; if $\sigma _ t^2 = t'\Sigma t \gt 0$, the scalar proof gives $t'\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \xrightarrow{d^\ast} \mathrm{N}(0, \sigma _ t^2)$, whence Lévy's continuity theorem along a.s.-subsequences yields $𝔼^\ast[\exp(i t'\sqrt{n}(\bar{Y}^\ast - \bar{Y}))] \xrightarrow{p} \exp(-\frac{1}{2}t'\Sigma t)$ for all $t \in ℝ^m$ and hence $\sqrt{n}(\bar{Y}^\ast - \bar{Y}) \xrightarrow{d^\ast} \mathrm{N}(0, \Sigma)$. (2) **Necessity of centering at $\bar{Y}$:** Centering at the population mean $\mu$ yields $\sqrt{n}(\bar{Y}^\ast - \mu) = \sqrt{n}(\bar{Y}^\ast - \bar{Y}) + \sqrt{n}(\bar{Y} - \mu)$, whose conditional law given $𝒳 _ n$ shifts by the non-vanishing random offset $Z _ n = \sqrt{n}(\bar{Y} - \mu) \xrightarrow{d} Z \sim \mathrm{N}(0, \Sigma)$ and thus converges in distribution (as a random measure) to the *random* law $\mathrm{N}(Z, \Sigma)$ rather than $\mathrm{N}(0, \Sigma)$. (3) **Sharpness and classic bootstrap failures:** Dropping $𝔼[\Vert Y _ i\Vert^2] \lt \infty$ (e.g. heavy-tailed $Y _ i$ in the $\alpha$-stable domain ${0 \lt \alpha \lt 2}$, Athreya (1987, Theorem 1)) destroys bootstrap consistency; likewise, even with bounded i.i.d. data, the $n\text{-out-of-}n$ bootstrap fails for non-Hadamard-differentiable or boundary problems such as $\theta = \max(\mu, 0)$ at $\mu = 0$ (Andrews (2000, Section 2), where $\sqrt{n}(\max(\bar{Y}^\ast, 0) - \max(\bar{Y}, 0)) \mid 𝒳 _ n \Rightarrow \max(Z + Z^\ast, 0) - \max(Z, 0) \neq \max(Z^\ast, 0){}$) and the sample maximum $\widehat{\theta} = Y _ {(n)}$ on $\mathop{\mathrm{Uniform}}\nolimits[0, \theta]$ (Bickel and Freedman (1981, Counterexample 2), where $ℙ^\ast(n(Y _ {(n)} - Y _ {(n)}^\ast)/Y _ {(n)} = 0) = 1 - (1 - 1/n)^n \to 1 - e^{-1} \approx 0.632$ vs the continuous $\mathop{\mathrm{Exp}}\nolimits(1)$ limit of $n(\theta - Y _ {(n)})/\theta$).

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 574-574; proof lines 1677-1695; manuscript p. 272.

**Note (references).** (1) Andrews, Donald W. K. (2000): “Inconsistency of the bootstrap when a parameter is on the boundary of the parameter space,” *Econometrica*, 68, 399-405. · [DOI 10.1111/1468-0262.00114](https://doi.org/10.1111/1468-0262.00114) (2) Athreya, Krishna B. (1987): “Bootstrap of the mean in the infinite variance case,” *The Annals of Statistics*, 15, 724-731. · [DOI 10.1214/aos/1176350371](https://doi.org/10.1214/aos/1176350371) (3) Bickel, Peter J. and David A. Freedman (1981): “Some asymptotic theory for the bootstrap,” *The Annals of Statistics*, 9, 1196-1217. · [DOI 10.1214/aos/1176345637](https://doi.org/10.1214/aos/1176345637) (4) Singh, Kesar (1981): “On the asymptotic accuracy of Efron’s bootstrap,” *The Annals of Statistics*, 9, 1187-1195. · [DOI 10.1214/aos/1176345636](https://doi.org/10.1214/aos/1176345636) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L597-L695)
