[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.5 projection condition and asymptotic score covariance)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
For an asymptotic distribution it is sufficient to consider the equation-by-equation projection model in which case

$$
    𝔼\left[X _ {j} e _ {j}\right]=0 . \qquad (11.9)
$$

where

$$
    \Omega=𝔼\left[\bar{X} _ {i}^{\prime} e _ {i} e _ {i}^{\prime} \bar{X} _ {i}\right]=𝔼\left[\bar{X} _ {i}^{\prime} \Sigma _ {i} \bar{X} _ {i}\right] .
$$

The matrix $\Omega$ is the covariance matrix of the variables $X _ {j i} e _ {j i}$ across equations.

**Note (addendum).** Mathematical completion: Under finite second moments $𝔼[Y _ {j}^{2}] \lt \infty$, $𝔼\Vert X _ {j}\Vert^{2} \lt \infty$, and $𝔼[X _ {j}X _ {j}^{\prime}] \gt 0$ for each $j = 1, \dots, m$, defining $\beta _ {j} := (𝔼[X _ {j}X _ {j}^{\prime}])^{-1}𝔼[X _ {j}Y _ {j}]$ makes $e _ {j} := Y _ {j} - X _ {j}^{\prime}\beta _ {j}$ satisfy equation-by-equation orthogonality $𝔼[X _ {j}e _ {j}] = 0$ (11.9), so the $\bar{k} \times 1$ stacked score $s _ {i} := \bar{X} _ {i}^{\prime}e _ {i} = (X _ {1i}^{\prime}e _ {1i}, \dots, X _ {mi}^{\prime}e _ {mi})^{\prime}$ has $𝔼[s _ {i}] = 0$ without requiring cross-equation orthogonality $𝔼[X _ {ji}e _ {\ell i}] = 0$ ($j \ne \ell$). Existence of $\Omega = 𝔼[s _ {i}s _ {i}^{\prime}] = 𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}]$ (whose $(j, \ell)$ block is $𝔼[e _ {ji}e _ {\ell i}X _ {ji}X _ {\ell i}^{\prime}]$) holds under finite fourth moments $\max _ {j}𝔼[Y _ {ji}^{4}] \lt \infty$ and $\max _ {j}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$. Note also a subtle distinction in the second equality $𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}] = 𝔼[\bar{X} _ {i}^{\prime}\Sigma _ {i}\bar{X} _ {i}]$: by `Theorem 2.3`, this holds whenever $\Sigma _ {i} := 𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}]$ is conditioned on the *union* $X _ {i} = (X _ {1i}, \dots, X _ {mi})$, where under mere projection (11.9) $\Sigma _ {i}$ is the conditional second-moment matrix of $e _ {i}$ (which coincides with $\mathop{\mathrm{var}}\nolimits[e _ {i} \mid X _ {i}]$ when $𝔼[e _ {i} \mid X _ {i}] = 0$).

**Note.** Section 11.4 defines the observation-level conditional error covariance matrix Sigma_i = E[e_i e_i' &#124; X_i]. Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 298-302, 322-328; manuscript p. 311.
