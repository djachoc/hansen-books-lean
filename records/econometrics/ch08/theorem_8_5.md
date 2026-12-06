[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.5

**Depends on:** Definition (8.4 homoskedastic CLS variance estimator), Theorem 8.1, Theorem 8.2, Theorem 8.3

**Regime.** Normal linear regression with constant conditional variance and the correct full-rank linear restriction (8.1), conditional on the design.

**Delivers.** Normal CLS coefficients, a chi-square scaled residual variance and a Student t statistic with n − k + q degrees of freedom.

**Statement.**
**Theorem 8.5** In the normal linear regression model (8.14)-(8.15) with constraint (8.1),

$$
    \begin{aligned}
    \widetilde{\beta} _ {\mathrm{cls}} & \sim \mathrm{\nobreakspace N}\left(\beta, 𝑽 _ {\widetilde{\beta}}^{0}\right) \cr
    \frac{(n-k+q) s _ {\mathrm{cls}}^{2}}{\sigma^{2}} & \sim \chi _ {n-k+q}^{2} \cr
    T & \sim t _ {n-k+q} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    \begin{aligned}
    (n-k+q) s _ {\mathrm{cls}}^{2} & =\widetilde{𝒆}^{\prime} \widetilde{𝒆} \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 \cr
    & =𝒆^{\prime}\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆 . \qquad (8.17)
    \end{aligned}
$$

**Proof.**
Now consider the distributional properties in the normal regression model $Y=X^{\prime} \beta+e$ with $e \sim \mathrm{N}\left(0, \sigma^{2}\right)$. By the linearity of Theorem 8.1.2, conditional on $𝑿, \widetilde{\beta} _ {\text {cls }}-\beta$ is normal. Given Theorems 8.2 and 8.3 we deduce that $\widetilde{\beta} _ {\text {cls }} \sim \mathrm{N}\left(\beta, 𝑽 _ {\widetilde{\beta}}^{0}\right)$.

Similarly, from Exericise 8.1 we know $\widetilde{𝒆}=\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆$ is linear in $𝒆$ so is also conditionally normal. Furthermore, since $\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-𝑿 𝑨\right)=0, \widetilde{𝒆}$ and $\widetilde{\beta} _ {\text {cls }}$ are uncorrelated and thus independent. Thus $s _ {\text {cls }}^{2}$ and $\widetilde{\beta} _ {\text {cls }}$ are independent.

From (8.17) and the fact that $𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}$ is idempotent with rank $n-k+q$ it follows that

$$
    s _ {\mathrm{cls}}^{2} \sim \sigma^{2} \chi _ {n-k+q}^{2} /(n-k+q) .
$$

It follows that the t-statistic has the exact distribution

$$
    T=\frac{\widehat{\beta} _ {j}-\beta _ {j}}{s\left(\widehat{\beta} _ {j}\right)} \sim \frac{\mathrm{N}(0,1)}{\sqrt{\chi _ {n-k+q}^{2} /(n-k+q)}} \sim t _ {n-k+q}
$$

a student $t$ distribution with $n-k+q$ degrees of freedom.

**Note (printed slip).** The proof prints “Exericise 8.1” for the residual identity in part 3 of Theorem 8.1.

**Note (printed slip).** The displayed t ratio prints a hat on the coefficient and on its standard error; the passage concerns the constrained estimator, written with a tilde elsewhere in the section, and the degrees of freedom n-k+q are those of CLS.

**Note (addendum).** Mathematical completion: Exact `Mathlib` / `StatLean` hypotheses require mutually independent observations in `Definition (5.5 normal regression model)` ($𝒆 \mid 𝑿 \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n}){}$) with $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and $𝑹^{\prime}\beta = 𝒄$; the $\chi _ {n-k+q}^{2}$ and $t _ {n-k+q}$ statements additionally require $n - k + q \ge 1$ and $\sigma^{2} \gt 0$, and the $t$-ratio $T = (\widetilde{\beta} _ {\mathrm{cls},j} - \beta _ {j})/s(\widetilde{\beta} _ {\mathrm{cls},j})$ *crucially requires* that the $j$-th unit vector satisfy $e _ {j} \notin \mathop{\mathrm{col}}\nolimits(𝑹)$, equivalently $[(𝑿^{\prime}𝑿)^{-1} - 𝑨] _ {jj} \gt 0$ (counterexample: under $\beta _ {2} = 0$ with $k = 2, q = 1$, for $j = 2$ we have $\widetilde{\beta} _ {\mathrm{cls},2} = 0 = \beta _ {2}$ and $s(\widetilde{\beta} _ {\mathrm{cls},2}) = 0$, making $T = 0/0$ undefined). *Completing the proof steps*: (1) Conditional on $𝑿$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, `Theorem 5.2` gives $\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿 \sim \mathrm{N}(\beta, 𝑽 _ {\widetilde{\beta}}^{0})$ (a singular Gaussian law on $B$ when $q \ge 1$). (2) Stacking $(\widetilde{\beta} _ {\mathrm{cls}} - \beta, \widetilde{𝒆})$ as a joint linear image of $𝒆 \mid 𝑿$ yields *joint* conditional normality (`Theorem 5.2`); using $𝑷𝑿 = 𝑿$ and $𝑨(𝑿^{\prime}𝑿)𝑨 = 𝑨$, $(𝑰 _ {n} - 𝑷 + 𝑿𝑨𝑿^{\prime})(𝑿(𝑿^{\prime}𝑿)^{-1} - 𝑿𝑨) = 𝑿𝑨(𝑰 _ {k} - 𝑿^{\prime}𝑿𝑨) = 0$, so item 2 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.13`, valid for singular covariances via characteristic functions) gives $\widetilde{\beta} _ {\mathrm{cls}} \perp \widetilde{𝒆} \mid 𝑿$ and hence $\widetilde{\beta} _ {\mathrm{cls}} \perp s _ {\mathrm{cls}}^{2} \mid 𝑿$. (3) By parts 4–5 of `Theorem 8.1` and `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`, $𝑴 _ {\mathrm{cls}} = 𝑯\mathop{\mathrm{diag}}\nolimits(𝑰 _ {n-k+q}, 0 _ {k-q})𝑯^{\prime}$ for an orthogonal $𝑯 = 𝑯(𝑿)$, so $𝒖 := \sigma^{-1}𝑯^{\prime}𝒆 \mid 𝑿 \sim \mathrm{N}(0, 𝑰 _ {n})$ gives $Q := (n - k + q)s _ {\mathrm{cls}}^{2}/\sigma^{2} = \sum _ {\ell=1}^{n-k+q}u _ {\ell}^{2} \mid 𝑿 \sim \chi _ {n-k+q}^{2}$ (item 4 of `Theorem 5.3`). (4) When $e _ {j} \notin \mathop{\mathrm{col}}\nolimits(𝑹)$, $e _ {j}^{\prime}((𝑿^{\prime}𝑿)^{-1} - 𝑨)e _ {j} = \Vert(𝑿^{\prime}𝑿)^{-1/2}(𝑰 _ {k} - 𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1})e _ {j}\Vert^{2} \gt 0$, so $Z _ {j} := (\widetilde{\beta} _ {\mathrm{cls},j} - \beta _ {j})/\sqrt{[𝑽 _ {\widetilde{\beta}}^{0}] _ {jj}} \mid 𝑿 \sim \mathrm{N}(0, 1)$ is independent of $Q \mid 𝑿$ and item 7 of `Theorem 5.3` gives $T = Z _ {j}/\sqrt{Q/(n - k + q)} \mid 𝑿 \sim t _ {n-k+q}$; because neither $\chi _ {n-k+q}^{2}$ nor $t _ {n-k+q}$ depends on $𝑿$, iterated expectations show both pivotal distributions hold unconditionally as well.

**Note.** Section 8.4 derives the conditional distributions, independence and resulting t ratio on the page preceding the theorem. Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 287-295; proof lines 265-281; manuscript p. 202.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1216-L1492). Also: [`theorem_8_5_diag_pos_iff`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1494-L1509)
