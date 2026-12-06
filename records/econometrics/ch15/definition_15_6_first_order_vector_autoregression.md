[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.6 first-order vector autoregression)

**Depends on:** Definition 15.1

**Statement.**
The **first-order vector autoregressive process**, denoted **VAR(1)**, is

$$
    Y _ {t}=a _ {0}+𝑨 _ {1} Y _ {t-1}+e _ {t}
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process.

We are interested in conditions under which $Y _ {t}$ is a stationary process. Let $\lambda _ {i}(𝑨)$ denote the $i^{t h}$ eigenvalue of $𝑨$.

**Note (addendum).** Mathematical completion: Here $\lambda _ 1(𝑨 _ 1), \dots, \lambda _ m(𝑨 _ 1) \in ℂ$ denote the $m$ complex roots (counted with algebraic multiplicity) of the characteristic polynomial $p _ {𝑨 _ 1}(\lambda) = \det(\lambda 𝑰 _ m - 𝑨 _ 1)$ over the algebraically closed field $ℂ$ (Horn and Johnson (2012, Definition 1.1.2)), with $\vert\lambda _ i(𝑨 _ 1)\vert = ((\mathop{\mathrm{Re}}\nolimits\lambda _ i)^2 + (\mathop{\mathrm{Im}}\nolimits\lambda _ i)^2)^{1/2}$ the complex modulus and $\rho(𝑨 _ 1) := \max _ {1 \le i \le m}\vert\lambda _ i(𝑨 _ 1)\vert$ the spectral radius. Note that $\rho(𝑨 _ 1) \lt 1$ is strictly weaker than an Euclidean operator-norm contraction $\Vert 𝑨 _ 1\Vert _ 2 \lt 1$ when $m \ge 2$: for the upper-triangular matrix $𝑨 _ 1$ with rows $(0, 2)$ and $(0, 0)$, $\rho(𝑨 _ 1) = 0 \lt 1$ and $𝑨 _ 1^2 = 𝟎$ (so $Y _ t = (𝑰 _ m + 𝑨 _ 1)a _ 0 + e _ t + 𝑨 _ 1 e _ {t-1}$ is stationary $\mathop{\mathrm{VMA}}\nolimits(1){}$), whereas $\Vert 𝑨 _ 1\Vert _ 2 = 2 \gt 1$.

**Note.** Section 15.6 VAR(1) Model. Source passage: Ch_15/Ch_15.md, lines 224-232; manuscript p. 517.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
