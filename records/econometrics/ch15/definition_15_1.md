[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition 15.1

**Depends on:** none

**Statement.**
**Definition 15.1** The vector process $e _ {t}$ is **multivariate white noise** if $𝔼\left[e _ {t}\right]=0$, $𝔼\left[e _ {t} e _ {t}^{\prime}\right]=\Sigma\lt\infty$, and $𝔼\left[e _ {t} e _ {t-\ell}^{\prime}\right]=0$ for ${\ell \neq 0}$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, $(e _ t) _ {t \in ℤ}$ is $m$-dimensional weak white noise iff $𝔼\Vert e _ t\Vert^2 \lt \infty$ with $𝔼[e _ t] = 0$, $𝔼[e _ t e _ t^{\prime}] = \Sigma \in ℝ^{m \times m}$ constant across $t$ ($\Sigma^{\prime} = \Sigma \ge 0$, with $\Sigma \lt \infty$ interpreted entrywise, equivalently $\mathop{\mathrm{tr}}\nolimits(\Sigma) = 𝔼\Vert e _ t\Vert^2 \lt \infty$), and $𝔼[e _ t e _ {t-\ell}^{\prime}] = 𝟎 _ {m \times m}$ for all $\ell \in ℤ \setminus \lbrace0\rbrace$ (which is equivalent to holding for all ${\ell \ge 1}$ since $𝔼[e _ t e _ {t+\ell}^{\prime}] = (𝔼[e _ {t+\ell}e _ t^{\prime}])^{\prime}$). As noted in Lütkepohl (2005, Definition 3.1), weak white noise is strictly weaker than both a martingale difference sequence ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$) and i.i.d. white noise: for $z _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 𝑰 _ m)$, $e _ t = z _ t \odot z _ {t-1}$ satisfies `Definition 15.1` with $\Sigma = 𝑰 _ m$ yet $𝔼[e _ t e _ t^{\prime} \mid ℱ _ {t-1}] = \mathop{\mathrm{diag}}\nolimits(z _ {t-1}^2) \ne \Sigma$.

**Note.** Section 15.3 Linear Projection. Source passage: Ch_15/Ch_15.md, lines 80-80; manuscript p. 513.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
