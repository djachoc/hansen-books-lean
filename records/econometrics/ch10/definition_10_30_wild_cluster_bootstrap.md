[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.30 wild cluster bootstrap)

**Depends on:** Definition (10.29 wild bootstrap)

**Statement.**
The **wild cluster bootstrap** fixes the clusters and regressors, and generates the bootstrap observations as

$$
    \begin{aligned}
    & 𝒀 _ {g}^{\ast}=𝑿 _ {g} \widehat{\beta}+𝒆 _ {g}^{\ast} \cr
    & 𝒆 _ {g}^{\ast}=\widehat{𝒆} _ {i} \xi _ {g}^{\ast}
    \end{aligned}
$$

where $\xi _ {g}^{\ast}$ is a scalar auxilary random variable as described in the previous section. Notice that $\xi _ {g}^{\ast}$ is interacted with the entire vector of residuals from cluster $g$. Cameron, Gelbach and Miller (2008) follow the recommendation of Davidson and Flachaire (2008) and use Rademacher random variables for $\xi _ {g}^{\ast}$.

**Note (printed slip).** The second line of the display prints $𝒆 _ {g}^{\ast}=\widehat{𝒆} _ {i} \xi _ {g}^{\ast}$. Read $𝒆 _ {g}^{\ast}=\widehat{𝒆} _ {g} \xi _ {g}^{\ast}$: the whole residual vector of cluster $g$ is multiplied by the scalar $\xi _ {g}^{\ast}$, as the sentence after the display says.

**Note (addendum).** Mathematical completion: Assigning a **single scalar multiplier $\xi _ g^\ast$ to every observation $j = 1, \dots, n _ g$ in cluster $g$** ($𝒆 _ g^\ast = \widehat{𝒆} _ g \xi _ g^\ast$ with $\xi _ 1^\ast, \dots, \xi _ G^\ast$ i.i.d., $𝔼^\ast[\xi _ g^\ast] = 0$, $𝔼^\ast[\xi _ g^{\ast2}] = 1$) is essential: it preserves arbitrary within-cluster covariance $𝔼^\ast[e _ {gi}^\ast e _ {gj}^\ast \mid 𝒳 _ n] = \widehat{e} _ {gi}\widehat{e} _ {gj} 𝔼[\xi _ g^{\ast2}] = \widehat{e} _ {gi}\widehat{e} _ {gj}$ for all $1 \le i, j \le n _ g$, so $\mathop{\mathrm{var}}\nolimits^\ast(\widehat{\beta}^\ast \mid 𝒳 _ n) = (𝑿'𝑿)^{-1}\negthinspace\left(\sum _ {g=1}^G \mkern0mu 𝑿 _ g'\widehat{𝒆} _ g\widehat{𝒆} _ g'𝑿 _ g\right)\negthinspace(𝑿'𝑿)^{-1} = \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR0}}$ while keeping $𝑿'𝑿 \gt 0$ fixed (Cameron, Gelbach, and Miller (2008)). Under Djogbenou, MacKinnon, and Nielsen (2019, Assumption 1–Assumption 3 and Theorem 3.1)—specifically independent clusters, positive definite scaled cluster-score variance, uniform ${2}r$-th ($r \ge 2$) moments, and the cluster-size heterogeneity rate $\mu _ n^{(r)/(2r-2)} \max _ {1 \le g \le G}(n _ g / n) \to 0$ (which requires $G \to \infty$ and no single cluster dominating variance)—the studentized wild cluster bootstrap $t$-ratio satisfies $\sup _ {x \in ℝ} \vert ℙ^\ast(T^\ast \le x) - ℙ(T \le x)\vert \xrightarrow{p} 0$ as $G \to \infty$. Notice also that with $G$ clusters and Rademacher multipliers $\xi _ g^\ast \in \lbrace-1, +1\rbrace$, the conditional bootstrap distribution has at most $2^G$ atoms (or $2^{G-1}$ for $\vert T^\ast\vert$), so when $G \le 12$ one should enumerate all $2^G$ sign configurations exactly (Webb (2023) proposes a 6-point multiplier distribution when $G \lt 12$ to smooth coarse $2^G$ discreteness).

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1590-1599; manuscript p. 297.

**Note (references).** (1) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (2) Davidson, Russell and Emmanuel Flachaire (2008): “The wild bootstrap, tamed at last,” *Journal of Econometrics*, 146, 162-169. · [DOI 10.1016/j.jeconom.2008.08.003](https://doi.org/10.1016/j.jeconom.2008.08.003) (3) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (4) Webb, Matthew D. (2023): “Reworking wild bootstrap-based inference for clustered errors,” *Canadian Journal of Economics*, 56, 839-858. · [DOI 10.1111/caje.12661](https://doi.org/10.1111/caje.12661)
