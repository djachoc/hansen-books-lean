[Econometrics: records](../README.md) / [`ch16`](README.md)

### Assumption 16.1

**Depends on:** none

**Regime.** Strictly stationary mean-zero difference process $\Delta Y _ t$ with no deterministic component, finite innovation covariance $\Sigma$, and Wold representation $\Delta Y _ t = \Theta(\mathrm{L}) e _ t$.

**Statement.**
**Assumption 16.1** $\Delta Y _ {t}$ is strictly stationary with no deterministic component, mean zero, and finite covariance matrix $\Sigma$. The coefficients of its Wold representation $\Delta Y _ {t}=\Theta(\mathrm{L}) e _ {t}$ satisfy

$$
    \sum _ {j=0}^{\infty}\left\Vert\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell}\right\Vert\lt\infty . \qquad (16.1)
$$

**Note (addendum).** Mathematical completion: Here $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \lt \infty$ denotes the finite positive-semidefinite covariance matrix of the white-noise Wold innovation $e _ {t} \in ℝ^{m}$ (`Theorem 15.2`, $\Theta _ {0} = 𝑰 _ {m}$, $\sum _ {\ell=0}^{\infty}\mathop{\mathrm{tr}}\nolimits(\Theta _ {\ell}\Sigma\Theta _ {\ell}^{\prime}) \lt \infty$), and $\Vert\cdot\Vert$ is any matrix norm on $ℝ^{m \times m}$. Notice that well-posedness of the inner tail sum $\sum _ {\ell=j+1}^{\infty}\Theta _ {\ell}$ and of $\Theta(1) = \sum _ {\ell=0}^{\infty}\Theta _ {\ell}$ (used in `Theorem 16.2`) requires convergence of $\sum _ {\ell=0}^{\infty}\Theta _ {\ell}$: a clean sufficient condition standard in Lean-4 / econometrics formalizations (Phillips and Solo (1992, Lemma 2.1)) is *1-summability* $\sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$, which simultaneously guarantees absolute summability $\sum _ {\ell=0}^{\infty}\Vert\Theta _ {\ell}\Vert \le \Vert\Theta _ {0}\Vert + \sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$ and (by Tonelli's theorem) $\sum _ {j=0}^{\infty}\Vert\sum _ {\ell=j+1}^{\infty}\Theta _ {\ell}\Vert \le \sum _ {j=0}^{\infty}\sum _ {\ell=j+1}^{\infty}\Vert\Theta _ {\ell}\Vert = \sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$, hence (16.1) (with exact equality when $m = 1$ and $\Theta _ {\ell} \ge 0$ for all ${\ell \ge 1}$). Note that 0-summability $\sum _ {\ell=0}^{\infty}\Vert\Theta _ {\ell}\Vert \lt \infty$ alone does *not* imply (16.1): for $\Theta _ {\ell} = \ell^{-3/2}$ (${\ell \ge 1}$), $\sum _ {\ell=1}^{\infty}\vert\Theta _ {\ell}\vert \lt \infty$, yet $\vert\sum _ {\ell=j+1}^{\infty}\Theta _ {\ell}\vert \sim 2j^{-1/2}$ is not even square-summable, violating (16.1).

**Note.** Imposes the 1-summability condition $\sum _ {j=0}^\infty \Vert\sum _ {\ell=j+1}^\infty \Theta _ \ell\Vert \lt \infty$ (16.1) on the Wold moving-average coefficient matrices of $\Delta Y _ t$, ensuring that the Beveridge-Nelson transitory lag polynomial $\Theta^\ast(z)$ has absolutely summable coefficients. Section 16.3 Beveridge-Nelson Decomposition. Source passage: Ch_16/Ch_16.md, lines 98-102; manuscript p. 552.

**Note (references).** (1) Phillips, Peter C. B. and Victor Solo (1992): “Asymptotics for linear processes,” *The Annals of Statistics*, 20, 971-1001. · [DOI 10.1214/aos/1176348666](https://doi.org/10.1214/aos/1176348666)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/WoldRepresentation.lean#L41-L56)
