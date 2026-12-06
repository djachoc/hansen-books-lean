[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.16

**Depends on:** Assumption 12.2, Theorem 12.1, Theorem 12.2, Definition (12.31 Sargan and Basmann overidentification test statistics)

**Regime.** i.i.d. with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2 under H_0: E[Ze] = 0; inherited: Assumption 12.2

**Delivers.** asymptotic null distribution S ->\_d chi^2\_{ell - k} and asymptotic size alpha of the Sargan overidentification test

**Statement.**
**Theorem 12.16** Under Assumption 12.2 and $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}$, then as $n \rightarrow \infty$, $S \rightarrow _ {d} \chi _ {\ell-k}^{2}$. For $c$ satisfying $\alpha=1-G _ {\ell-k}(c), ℙ\left[S\gt c \mid ℍ _ {0}\right] \rightarrow \alpha$ so the test "Reject $ℍ _ {0}$ if $S\gt c$ " has asymptotic size $\alpha$.

**Proof.**
We now prove Theorem 12.16. The statistic $S$ is invariant to rotations of $𝒁$ (replacing $𝒁$ with $𝒁 𝑪$ ) so without loss of generality we assume $𝔼\left[Z Z^{\prime}\right]=𝑰 _ {\ell}$. As $n \rightarrow \infty, n^{-1 / 2} 𝒁^{\prime} 𝒆 \xrightarrow[d]{ } \sigma Z$ where $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {\ell}\right)$. Also $\frac{1}{n} 𝒁^{\prime} 𝒁 \xrightarrow[p]{ } 𝑰 _ {\ell}$ and $\frac{1}{n} 𝒁^{\prime} 𝑿 \xrightarrow[p]{ } 𝑸$, say. Then

$$
    \begin{aligned}
    n^{-1 / 2} 𝒁^{\prime} \widehat{𝒆} & =\left(𝑰 _ {\ell}-\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\right) n^{-1 / 2} 𝒁^{\prime} 𝒆 \cr
    & \xrightarrow[d]{ } \sigma\left(𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} 𝑸\right)^{-1} 𝑸^{\prime}\right) \mathrm{Z} .
    \end{aligned}
$$

Since $\widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$ it follows that

$$
    S \underset{d}{\longrightarrow} \mathrm{Z}^{\prime}\left(𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} 𝑸\right)^{-1} 𝑸^{\prime}\right) \mathrm{Z} \sim \chi _ {\ell-k}^{2} .
$$

The distribution is $\chi _ {\ell-k}^{2}$ because $𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} 𝑸\right)^{-1} 𝑸^{\prime}$ is idempotent with rank $\ell-k$.

**Note (addendum).** Mathematical completion: Exact `Mathlib` hypotheses for `Theorem 12.16` include overidentification **$\ell \gt k$** (omitted from the printed statement: if $\ell = k$, (12.25) gives $𝒁^{\prime}\widehat{𝒆} = 0$ identically so $S \equiv 0$, whereas $\chi _ {0}^{2}$ is degenerate at ${0}$ without a continuous positive quantile!), `Assumption 12.2`, and conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2}$ (note that part 4 of `Assumption 12.2`, $\Omega = 𝔼[ZZ^{\prime}e^{2}] = \sigma^{2}𝑸 _ {ZZ} \gt 0$, automatically forces $\sigma^{2} \gt 0$!). Complete verification of every proof step: (1) *Invariance to* $\mathrm{GL} _ {\ell}(ℝ)$: Replacing $𝒁$ with $𝒁𝑪$ ($𝑪 := 𝑸 _ {ZZ}^{-1/2} \in \mathrm{GL} _ {\ell}(ℝ)$, `Definition (A.13 matrix square root)`) leaves $𝑷 _ {𝒁}$, $\widehat{\beta} _ {2\mathrm{sls}}$, $\widehat{𝒆}$, $\widehat{\sigma}^{2}$, and $S$ identically unchanged while normalizing $𝔼[ZZ^{\prime}] = 𝑰 _ {\ell}$ and $\Omega = \sigma^{2}𝑰 _ {\ell}$. (2) *Quadratic-form rank and Slutsky*: Under $𝔼[ZZ^{\prime}] = 𝑰 _ {\ell}$, $𝑸 := 𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$ has $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ (part 6 of `Assumption 12.1`), so $𝑸^{\prime}𝑸 \gt 0$ (`Theorem A.4`) and $𝑴 _ {𝑸} := 𝑰 _ {\ell} - 𝑸(𝑸^{\prime}𝑸)^{-1}𝑸^{\prime}$ is symmetric idempotent with $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {𝑸}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {𝑸}) = \ell - \mathop{\mathrm{tr}}\nolimits((𝑸^{\prime}𝑸)^{-1}𝑸^{\prime}𝑸) = \ell - k \ge 1$ (`Theorem A.2`). By `Theorem 12.2` and `Theorem 12.3`, $n^{-1/2}𝒁^{\prime}𝒆 \xrightarrow{d} \sigma\mathrm{Z}$ ($\mathrm{Z} \sim \mathrm{N}(0, 𝑰 _ {\ell}){}$) and $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2} \gt 0$, so `Theorem 6.6`, Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`) and `Theorem 6.7` give $S \xrightarrow{d} \mathrm{Z}^{\prime}𝑴 _ {𝑸}\mathrm{Z} \sim \chi _ {\ell - k}^{2}$ (`Theorem 5.3`), and continuity of $G _ {\ell - k}$ on $ℝ$ for $\ell - k \ge 1$ gives $ℙ(S \gt c \mid ℍ _ {0}) \to \alpha$. (3) *Failure under heteroskedasticity versus Hansen's* $J$ *test*: When $𝔼[e^{2} \mid Z]$ varies with $Z$ so $\Omega \neq \sigma^{2}𝑰 _ {\ell}$, the exact same algebra yields $S \xrightarrow{d} \sigma^{-2}\xi^{\prime}𝑴 _ {𝑸}\xi$ where $\xi \sim \mathrm{N}(0, \Omega)$, a non-pivotal weighted sum $\sum _ {j=1}^{\ell - k}\lambda _ {j}\chi _ {1,j}^{2}$ of independent $\chi _ {1}^{2}$ variables whose tail probability differs from $\chi _ {\ell - k}^{2}$; valid overidentification testing under heteroskedasticity requires Hansen's two-step GMM $J$ statistic (`Theorem 13.14`; Hansen (1982, Theorem 4.1); Newey and McFadden (1994, Result (the chi-square limit of the overidentification test statistic))).

**Note.** The proof via instrument rotation and idempotent quadratic form of rank $\ell - k$ appears near the end of Section 12.31. In the manuscript paragraph following the proof (p. 378), the Stata command is printed as `ivregres liml` (missing the final `s`); read `ivregress liml`. Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2243-2243; proof lines 2256-2271; manuscript p. 377.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L3181-L3224)
