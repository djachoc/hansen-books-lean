[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 quantile estimator types)

**Depends on:** Definition (11.13 empirical quantile interval), Definition (11.13 empirical quantile)

**Statement.**
A number of estimators for $q(\alpha)$ have been proposed and been implemented in standard software. We will describe four of these estimators, using the labeling system expressed in the R documentation.

The Type 1 estimator is the empirical quantile, $\widehat{q}^{1}(\alpha)=\widehat{q}(\alpha)$.

The Type 2 estimator takes the midpoint of the empirical quantile interval $\left[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)\right]$. Thus the estimator is $\widehat{q}^{2}(\alpha)=\left(X _ {(j)}+X _ {(j+1)}\right) / 2$ when $n \alpha$ is an integer, and $X _ {(j)}$ otherwise. This is the method implemented in Stata. Quantiles can be obtained by the `summarize`, `detail`, `xtile`, `pctile`, and `_pctile` commands.

The Type 5 estimator defines $m=n \alpha+0.5, \ell=\mathop{\mathrm{int}}\nolimits(m)$ (integer part), and $r=m-\ell$ (remainder). It then sets $\widehat{q}^{5}(\alpha)$ as a weighted average of $X _ {(\ell)}$ and $X _ {(\ell+1)}$, using the interpolating weights ${1}-r$ and $r$, respectively. This is the method implemented in MATLAB and can be obtained by the `quantile` command.

The Type 7 estimator defines $m=n \alpha+1-\alpha, \ell=\mathop{\mathrm{int}}\nolimits(m)$, and $r=m-\ell$. It then sets $\hat{q}^{7}(\alpha)$ as a weighted average of $X _ {(\ell)}$ and $X _ {(\ell+1)}$, using the interpolating weights ${1}-r$ and $r$, respectively. This is the default method implemented in R, and can be obtained by the `quantile` command. The other methods (including Types 1, 2, and 5) can be obtained in R by specifying the Type as an option.

The Type 5 and 7 estimators may not be immediately intuitive. What they implement is to first smooth the empirical distribution function by interpolation, thus creating a strictly increasing estimator, and then inverting the interpolated EDF to obtain the corresponding quantile. The two methods differ in terms of how they implement interpolation. The estimates lie in the interval $\left[X _ {(j-1)}, X _ {(j+1)}\right]$ where $j=\lceil n \alpha\rceil$, but do not necessarily lie in the empirical quantile interval $\left[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)\right]$.

**Note (addendum).** Mathematical completion: For $\alpha \in (0, 1)$ and $n \ge 2$, Type 7 always has $1 \lt m = 1 + (n - 1)\alpha \lt n$ so $\ell, \ell + 1 \in \lbrace1, \dots, n\rbrace$, whereas Type 5 has $m = n\alpha + 0.5 \lt 1$ ($\ell = 0$) when $\alpha \lt \frac{1}{2n}$ and $m \ge n$ ($\ell + 1 = n + 1$) when $\alpha \ge 1 - \frac{1}{2n}$, where standard implementations clamp $\widehat{q}^{5}(\alpha)$ to $X _ {(1)}$ and $X _ {(n)}$ respectively (Hyndman and Fan (1996); similarly at $\alpha = 1$, $\widehat{q}^{2}(1) = \widehat{q}^{7}(1) = X _ {(n)}$). To verify the sandwich property for $j = \lceil n\alpha \rceil$ (where $j - 1 \lt n\alpha \le j$): for Type 5 on $\frac{1}{2n} \le \alpha \lt 1 - \frac{1}{2n}$, $j - \frac{1}{2} \lt m \le j + \frac{1}{2}$ forces $\ell = \lfloor m \rfloor \in \lbrace j - 1, j\rbrace$, and for Type 7 on $(0, 1)$, $j - 1 \lt n\alpha + 1 - \alpha \lt j + 1$ likewise forces $\ell \in \lbrace j - 1, j\rbrace$; thus in all cases Types 1, 2, 5, and 7 lie in $[X _ {(\max(1, j-1))}, X _ {(\min(n, j+1))}]$ (and in $[X _ {(j-1)}, X _ {(j+1)}]$ whenever $2 \le j \le n - 1$, i.e. $n \gt \max(1/\alpha, 1/(1 - \alpha))$, which by van der Vaart (1998, Lemma 21.7) with $k _ {n}/n = \alpha + O(n^{-1}) = \alpha + o(n^{-1/2})$ also makes all four types $\sqrt{n}$-asymptotically equivalent: $\sqrt{n}(\widehat{q}^{s}(\alpha) - \widehat{q}^{1}(\alpha)) = o _ {p}(1)$ under Theorem 11.9).

**Note.** The four estimators are Types 1, 2, 5 and 7. Section 6.16 defines the order statistics used in the interpolation formulas. Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 954-964; manuscript p. 243.

**Note (references).** (1) Hyndman, Rob J. and Yanan Fan (1996): “Sample quantiles in statistical packages,” *The American Statistician*, 50, 361-365. · [DOI 10.1080/00031305.1996.10473566](https://doi.org/10.1080/00031305.1996.10473566) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
