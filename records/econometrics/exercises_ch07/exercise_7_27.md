[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.27

**Depends on:** Theorem 7.1, Theorem 7.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.27** The model is $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$. An econometrician is worried about the impact of some unusually large values of the regressors. The model is thus estimated on the subsample for which $\left\vert X _ {i}\right\vert \leq c$ for some fixed $c$. Let $\widetilde{\beta}$ denote the OLS estimator on this subsample. It equals

$$
    \widetilde{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq c\right\rbrace\right) .
$$

(a) Show that $\widetilde{\beta} \xrightarrow[p]{ } \beta$.

(b) Find the asymptotic distribution of $\sqrt{n}(\widetilde{\beta}-\beta)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret $\vert X _ {i}\vert \le c$ for $X _ {i} \in ℝ^{k}$ as $\Vert X _ {i}\Vert \le c$ (or $\max _ {1 \le j \le k}\vert X _ {ij}\vert \le c$, with $c \ge 1$ if $X$ includes an intercept), and assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, positive definiteness of the truncated design matrix $𝔼[XX'\mathbb{1}\lbrace\Vert X\Vert \le c\rbrace] \gt 0$ (requiring $ℙ(\Vert X\Vert \le c) \gt 0$ and no collinearity on the truncated support), $𝔼[\vert e\vert\mathbb{1}\lbrace\Vert X\Vert \le c\rbrace] \lt \infty$ for part (a), and $𝔼[e^{2}\mathbb{1}\lbrace\Vert X\Vert \le c\rbrace] \lt \infty$ for part (b).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1626-1634; manuscript p. 195.
