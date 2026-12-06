[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.9 normalized regressor length)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.7 series weight functions and kernel representation)

**Statement.**
Define

$$
    \zeta _ {K}(x)=\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(x)\right)^{1 / 2} \qquad (20.15)
$$

$$
    \zeta _ {K}=\sup _ {x} \zeta _ {K}(x) \qquad (20.16)
$$

where $𝑸 _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]$ is the population design matrix given the regressors $X _ {K}$. This implies that for all realizations of $X _ {K}$

$$
    \left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{1 / 2} \leq \zeta _ {K} . \qquad (20.17)
$$

The constant $\zeta _ {K}(x)$ is the normalized length of the regressor vector $X _ {K}(x)$. The constant $\zeta _ {K}$ is the maximum normalized length. Their values are determined by the basis function transformations and the distribution of $X$. They are invariant to rescaling $X _ {K}$ or linear rotations.

**Note (addendum).** Mathematical completion: Well-posedness of $\zeta _ {K}(x) = (X _ {K}(x)^{\prime}𝑸 _ {K}^{-1}X _ {K}(x))^{1/2}$ requires $𝟎 \lt 𝑸 _ {K} \lt \infty$, and for the supremum $\zeta _ {K} = \sup _ {x}\zeta _ {K}(x)$ to be finite on unbounded ambient space $ℝ^{d}$, the supremum must be restricted to the compact support $S = \mathop{\mathrm{supp}}\nolimits(P _ {X})$ ($\zeta _ {K} := \sup _ {x \in S}\zeta _ {K}(x){}$): for any polynomial basis of degree $p \ge 1$, $\lim _ {\vert x\vert\to\infty}\zeta _ {K}(x) = +\infty$. By `Definition (20.2 basis transformations and linear series expansion)`, $\zeta _ {K}(x) = \Vert 𝑸 _ {K}^{-1/2}X _ {K}(x)\Vert _ {2}$ is invariant to nonsingular linear reparameterizations $Z _ {K} = 𝑨X _ {K}$, equals the dual representation $\zeta _ {K}(x) = \sup\lbrace\vert g(x)\vert/\Vert g\Vert _ {L^{2}(P _ {X})} : g \in \mathop{\mathrm{span}}\nolimits(X _ {K}) \setminus \lbrace0\rbrace\rbrace$ (by Cauchy-Schwarz in `Result (Schwarz Inequality B.12)`), and satisfies the universal lower bound $\zeta _ {K}^{2} \ge 𝔼[\zeta _ {K}(X)^{2}] = \mathop{\mathrm{tr}}\nolimits(𝑸 _ {K}^{-1}𝔼[X _ {K}X _ {K}^{\prime}]) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$, so $\zeta _ {K} \ge K^{1/2}$ for every basis and every distribution $P _ {X}$ (Newey (1997, Section 2)); moreover, whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ ($c^{\prime}X _ {K}(\cdot) \equiv 1$), $1 = \vert c^{\prime}X _ {K}(x)\vert \le (c^{\prime}𝑸 _ {K}c)^{1/2}\zeta _ {K}(x) = \zeta _ {K}(x)$, giving $\zeta _ {K}(x) \ge 1$ for all $x$.

**Note.** Defines the pointwise normalized regressor length $\zeta _ K(x) = (X _ K(x)^{\prime} 𝑸 _ K^{-1} X _ K(x))^{1/2}$ in (20.15), its supremum $\zeta _ K = \sup _ x \zeta _ K(x)$ in (20.16), and the realization bound (20.17), noting invariance to nonsingular linear transformations of $X _ K$. Section 20.9 Regressor Bounds. Source passage: Ch_20/Ch_20.md, lines 369-385; manuscript p. 717.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)
