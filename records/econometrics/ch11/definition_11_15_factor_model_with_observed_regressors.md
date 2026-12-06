[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.15 factor model with observed regressors)

**Depends on:** Definition (11.13 factor model)

**Statement.**
Consider the model

$$
    X=\Lambda F+𝑩 Z+e
$$

where $X$ and $e$ are $k \times 1, \Lambda$ is $k \times r, F$ is $r \times 1, 𝑩$ is $k \times \ell$, and $Z$ is ${\ell \times 1}$.

**Note (addendum).** Mathematical completion: Because the $k \times \ell$ coefficient matrix $𝑩$ on $Z \in ℝ^{\ell}$ is unrestricted across all $k$ equations while $F \in ℝ^{r}$ is latent, $(\Lambda F, 𝑩)$ is **not** separately identified without an orthogonality restriction between $F$ and $Z$: for any $r \times \ell$ matrix $𝑪$, setting $\widetilde{F} := F - 𝑪Z$ and $\widetilde{𝑩} := 𝑩 + \Lambda 𝑪$ yields the identical representation $\Lambda\widetilde{F} + \widetilde{𝑩}Z + e = \Lambda F + 𝑩Z + e$! Separate identification of $𝑩$ (with $𝔼[ZZ^{\prime}] \gt 0$) therefore requires $𝔼[FZ^{\prime}] = 0$ in addition to $𝔼[Ze^{\prime}] = 0$ and $𝔼[Fe^{\prime}] = 0$ (unless $𝑩$ carries exclusion/common-slope restrictions across equations $j = 1, \dots, k$, as in interactive fixed-effects panel models where regressors vary across both $j$ and $i$).

**Note.** Section 11.15 Factor Models with Additional Regressors. Source passage: Ch_11/Ch_11.md, lines 1018-1024; manuscript p. 327.
