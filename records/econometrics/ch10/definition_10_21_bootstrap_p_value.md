[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.21 bootstrap p-value)

**Depends on:** Definition (10.19 bootstrap t-ratio)

**Statement.**
It is generally better to report p-values rather than critical values. Recall that a p-value is $p=1- G _ {n}(\vert T\vert)$ where $G _ {n}(u)$ is the null distribution of the statistic $\vert T\vert$. The bootstrap p-value is defined as $p^{\ast}=1-G _ {n}^{\ast}(\vert T\vert)$, where $G _ {n}^{\ast}(u)$ is the bootstrap distribution of $\left\vert T^{\ast}\right\vert$. This is estimated from the bootstrap algorithm as

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\left\vert T^{\ast}(b)\right\vert\gt\vert T\vert\right\rbrace,
$$

the percentage of bootstrap t-statistics that are larger than the observed t-statistic. Intuitively, we want to know how "unusual" is the observed statistic $T$ when the null hypothesis is true. The bootstrap algorithm generates a large number of independent draws from the distribution $T^{\ast}$ (which is an approximation to the unknown distribution of $T$ ). If the percentage of the $\left\vert T^{\ast}\right\vert$ that exceed $\vert T\vert$ is very small (say 1\%) this tells us that $\vert T\vert$ is an unusually large value. However, if the percentage is larger, say 15\%, then we cannot interpret $\vert T\vert$ as unusually large.

**Note (addendum).** Mathematical completion: Conditional on $𝒳 _ n$ (and hence on $T$), $B p^\ast = \sum _ {b=1}^B \mathbb{1}\lbrace\vert T^\ast(b)\vert \gt \vert T\vert\rbrace \sim \mathop{\mathrm{Binomial}}\nolimits(B, p _ \infty^\ast)$ where $p _ \infty^\ast = ℙ^\ast(\vert T^\ast\vert \gt \vert T\vert \mid 𝒳 _ n) = 1 - G _ {\vert T^\ast\vert}^\ast(\vert T\vert)$ is the ideal bootstrap $p$-value, so $𝔼^\ast[p^\ast \mid 𝒳 _ n] = p _ \infty^\ast$ and $\mathop{\mathrm{var}}\nolimits^\ast(p^\ast \mid 𝒳 _ n) = p _ \infty^\ast(1 - p _ \infty^\ast)/B \le 1/(4B)$. In $\text{finite-}B$ Monte Carlo testing (Hall (1986); Davison and Hinkley (1997, Section 4.2); MacKinnon (2009)), when $(B + 1)\alpha$ is an integer (e.g. $B = 999$ or $B = 9999$ at $\alpha = 0.05$ or ${0.01}$), replacing $p^\ast$ by the $(B+1)$-adjusted $p$-value $\widetilde{p} _ B^\ast = \frac{1 + \sum _ {b=1}^B \mathbb{1}\lbrace\vert T^\ast(b)\vert \ge \vert T\vert\rbrace}{B + 1}$ eliminates $\text{finite-}B$ size distortion whenever $(\vert T\vert, \vert T^\ast(1)\vert, \dots, \vert T^\ast(B)\vert)$ are exchangeable (or i.i.d. up to higher-order Edgeworth error, where rank uniformity among $B + 1$ continuous i.i.d. draws gives $ℙ(\widetilde{p} _ B^\ast \le \alpha) = \frac{\lfloor (B+1)\alpha \rfloor}{B + 1} = \alpha$ without requiring $B \to \infty$!).

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1183-1189; manuscript p. 287.

**Note (references).** (1) Davison, A. C. and D. V. Hinkley (1997): *Bootstrap Methods and their Application*, Cambridge University Press. · [DOI 10.1017/cbo9780511802843](https://doi.org/10.1017/cbo9780511802843) (2) Hall, Peter (1986): “On the number of bootstrap simulations required to construct a confidence interval,” *The Annals of Statistics*, 14, 1453-1462. · [DOI 10.1214/aos/1176350169](https://doi.org/10.1214/aos/1176350169) (3) MacKinnon, James G. (2009): “Bootstrap hypothesis testing,” in David A. Belsley and Erricos John Kontoghiorghes (editors) *Handbook of Computational Econometrics*, 183-213, Wiley. · [DOI 10.1002/9780470748916.ch6](https://doi.org/10.1002/9780470748916.ch6)
