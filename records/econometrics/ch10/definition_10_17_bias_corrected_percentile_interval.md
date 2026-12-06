[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.17 bias-corrected percentile interval)

**Depends on:** Definition (10.8 percentile interval)

**Statement.**
To reduce the bias problem Efron (1982) introduced the **bias-corrected (BC) percentile interval**. The justification is heuristic but there is considerable evidence that the bias-corrected method is an important improvement on the percentile interval.

The construction is based on the assumption is that there is a an unknown but strictly increasing transformation $\psi(\theta)$ and unknown constant $z _ {0}$ such that

$$
    Z=\psi(\widehat{\theta})-\psi(\theta)+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.21)
$$

(The assumption that $Z$ is normal is not critical. It could be replaced by any known symmetric and invertible distribution.) Let $\Phi(x)$ denote the normal distribution function, $\Phi^{-1}(p)$ its quantile function, and $z _ {\alpha}=\Phi^{-1}(\alpha)$ the normal critical values. Then the BC interval can be constructed from the bootstrap estimators $\widehat{\theta} _ {b}^{\ast}$ and bootstrap quantiles $q _ {\alpha}^{\ast}$ as follows. Set

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\widehat{\theta} _ {b}^{\ast} \leq \widehat{\theta}\right\rbrace \qquad (10.22)
$$

and

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

$p^{\ast}$ is a measure of median bias, and $z _ {0}$ is $p^{\ast}$ transformed into normal units. If the bias of $\widehat{\theta}$ is zero then $p^{\ast}=0.5$ and $z _ {0}=0$. If $\widehat{\theta}$ is upwards biased then $p^{\ast}\lt0.5$ and $z _ {0}\lt0$. Conversely if $\widehat{\theta}$ is dowward biased then $p^{\ast}\gt0.5$ and $z _ {0}\gt0$. Define for any $\alpha$ an adjusted version

$$
    x(\alpha)=\Phi\left(z _ {\alpha}+2 z _ {0}\right) . \qquad (10.24)
$$

If $z _ {0}=0$ then $x(\alpha)=\alpha$. If $z _ {0}\gt0$ then $x(\alpha)\gt\alpha$, and conversely when $x(\alpha)\lt0$. The BC interval is

$$
    C^{\mathrm{bc}}=\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right] . \qquad (10.25)
$$

Essentially, rather than going from the 2.5\% to 97.5\% quantile, the BC interval uses adjusted quantiles, with the degree of adjustment depending on the extent of the bias.

**Note (printed slip).** After (10.24) the text prints “If $z _ {0}\gt0$ then $x(\alpha)\gt\alpha$, and conversely when $x(\alpha)\lt0$”. Read “conversely when $z _ {0}\lt0$” (then $x(\alpha)\lt\alpha$); $x(\alpha)$ is a probability and cannot be negative.

**Note (addendum).** Mathematical completion: Well-posedness of (10.23)–(10.25) in finite samples requires $0 \lt p^\ast \lt 1$ so $z _ 0^\ast = \Phi^{-1}(p^\ast) \in ℝ$ is finite (if $p^\ast = 0$ or $p^\ast = 1$, i.e. all $B$ bootstrap draws lie strictly on one side of $\widehat{\theta}$, $z _ 0^\ast = \pm\infty$ and $x(\alpha) \in \lbrace0, 1\rbrace$, degenerating the interval to sample extrema; under `Theorem 10.13` with $F _ \xi(0) \in (0, 1)$, $p^\ast \xrightarrow{p^\ast} F _ \xi(0) \in (0, 1)$ as $n, B \to \infty$, so $0 \lt p^\ast \lt 1$ holds with probability approaching ${1}$). Notice also a minor typo in the prose after (10.24): "conversely when $x(\alpha) \lt 0$" should read "conversely when $z _ 0 \lt 0$" (since $x(\alpha) = \Phi(z _ \alpha + 2z _ 0) \in (0, 1)$ is always positive, and $z _ 0 \lt 0 \implies x(\alpha) \lt \alpha$).

**Note.** Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 838-870; manuscript p. 279-280.

**Note (references).** (1) Efron, Bradley (1982): *The Jackknife, the Bootstrap, and Other Resampling Plans*, Society for Industrial and Applied Mathematics. · [DOI 10.1137/1.9781611970319](https://doi.org/10.1137/1.9781611970319)
