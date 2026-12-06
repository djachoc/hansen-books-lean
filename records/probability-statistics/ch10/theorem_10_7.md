[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.7

**Depends on:** Theorem 10.6, Definition (10.11 transformation Jacobian), Theorem 10.4, Theorem 2.10, Theorem 4.11

**Regime.** i.i.d. model, positive definite information, locally continuously differentiable transformation and unbiased transformed-parameter estimator, inherited: Theorem 10.6.

**Delivers.** Covariance lower bound for an unbiased estimator of a smooth parameter transformation.

**Statement.**
**Theorem 10.7** **Cramér-Rao Lower Bound for Transformations**. Assume the conditions of Theorem 10.6, $ℐ _ {\theta}\gt0$, and that $h(u)$ is continuously differentiable at $\theta _ {0}$. If $\widetilde{\beta}$ is an unbiased estimator of $\beta$ then $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq n^{-1} 𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯$.

**Proof.**
The proof is similar to that of Theorem 10.6. Let $\widetilde{\beta}=\widetilde{\beta}(X)$ be an unbiased estimator of $\beta$. Unbiasedness implies

$$
    h(\theta)=\beta=𝔼 _ {\theta}[\tilde{\beta}(X)]=\int \tilde{\beta}(x) f(x \mid \theta) d x .
$$

The vector derivative of the left side is

$$
    \frac{\partial}{\partial \theta^{\prime}} h(\theta)=𝑯^{\prime}
$$

and the vector derivative of the right side is

$$
    \frac{\partial}{\partial \theta^{\prime}} \int \widetilde{\beta}(x) f(x \mid \theta) d x=\int \widetilde{\beta}(x) \frac{\partial}{\partial \theta^{\prime}} \log f(x \mid \theta) f(x \mid \theta) d x .
$$

Evaluated at the true value this is

$$
    𝔼\left[\widetilde{\beta} S _ {n}\left(\theta _ {0}\right)^{\prime}\right]=𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right] .
$$

Setting the two derivatives equal we obtain

$$
    𝑯^{\prime}=𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right] .
$$

Post-multiply by $ℐ _ {\theta}^{-1} 𝑯$ to obtain

$$
    𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯=𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right] .
$$

For simplicity take the case of scalar $\beta$, in which case the above is a single equation. Applying the expectation (Theorem 2.10) and Cauchy-Schwarz (Theorem 4.11) inequalities

$$
    \begin{aligned}
    𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯 & =\left\vert 𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right]\right\vert \cr
    & \leq 𝔼\left\vert\left(\widetilde{\beta}-\beta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right\vert \cr
    & \leq\left(𝔼\left[\left(\widetilde{\beta}-\beta _ {0}\right)^{2}\right] 𝔼\left[\left(S _ {n}\left(\theta _ {0}\right)^{\prime} ℐ _ {\theta}^{-1} 𝑯\right)^{2}\right]\right)^{1 / 2} \cr
    & =(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}])^{1 / 2}\left(𝑯^{\prime} ℐ _ {\theta}^{-1} 𝔼\left[S _ {n}\left(\theta _ {0}\right) S _ {n}\left(\theta _ {0}\right)^{\prime}\right] ℐ _ {\theta}^{-1} 𝑯\right)^{1 / 2} \cr
    & =(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}])^{1 / 2}\left(n 𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯\right)^{1 / 2}
    \end{aligned}
$$

which implies

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq n^{-1} 𝑯^{\prime} ℐ _ {\theta}^{-1} 𝑯 .
$$

**Note (addendum).** Mathematical completion: Assume the regularity conditions of `Theorem 10.6`, $ℐ _ {\theta} \gt 0$, Fréchet differentiability of $h : \Theta \to ℝ^{\ell}$ at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ (continuity of $D h$ near $\theta _ {0}$ is not needed), $𝔼 _ {\theta _ {0}}\Vert\widetilde{\beta}(X)\Vert^{2} \lt \infty$, local unbiasedness $𝔼 _ {\theta}[\widetilde{\beta}(X)] = h(\theta)$ for all $\theta$ in an open neighborhood $U \subseteq \Theta$ of $\theta _ {0}$, and a joint envelope $\sup _ {\theta \in U}\Vert\widetilde{\beta}(x)\Vert\thinspace\Vert\nabla _ {\theta} f _ {n}(x \mid \theta)\Vert \le H _ {\beta}(x) \in L^{1}(\mu^{\otimes n})$ justifying `Theorem A.26` in differentiating $\int _ {𝒳^{n}} \widetilde{\beta}(x)f _ {n}(x \mid \theta)\thinspace d\mu^{\otimes n}(x) = h(\theta)$ at $\theta _ {0}$ (or DQM as in van der Vaart (1998, Theorem 7.2)) to obtain $𝔼 _ {\theta _ {0}}[(\widetilde{\beta} - \beta _ {0})S _ {n}(\theta _ {0})'] = 𝑯'$ where $\beta _ {0} = h(\theta _ {0})$. In the printed scalar proof ($\ell = 1$), dividing by $(n𝑯'ℐ _ {\theta}^{-1}𝑯)^{1/2}$ requires $𝑯 \ne 0$ (when $𝑯 = 0$, $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \ge 0$ holds trivially). For the omitted general vector case ${\ell \ge 1}$ (van der Vaart (1998, Theorem 7.2), Bickel, Klaassen, Ritov, and Wellner (1993, Proposition 2.4.1)), let $𝑽 _ {\beta} = \mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\beta}]$; since $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[S _ {n}(\theta _ {0})] = nℐ _ {\theta} \gt 0$, the $(\ell + m) \times (\ell + m)$ joint covariance matrix

$$
    \mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}\begin{pmatrix}\widetilde{\beta} - \beta _ {0} \cr S _ {n}(\theta _ {0})\end{pmatrix} = \begin{bmatrix}𝑽 _ {\beta} & 𝑯' \cr 𝑯 & nℐ _ {\theta}\end{bmatrix}
$$

is positive semidefinite. Pre- and post-multiplying by $[𝑰 _ {\ell} \mkern5mu \mkern5mu -n^{-1}𝑯'ℐ _ {\theta}^{-1}]$ and its transpose yields $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\beta} - \beta _ {0} - n^{-1}𝑯'ℐ _ {\theta}^{-1}S _ {n}(\theta _ {0})] = 𝑽 _ {\beta} - n^{-1}𝑯'ℐ _ {\theta}^{-1}𝑯 \ge 0$ for every ${\ell \ge 1}$ without division by zero, with equality iff $\widetilde{\beta} - \beta _ {0} = n^{-1}𝑯'ℐ _ {\theta}^{-1}S _ {n}(\theta _ {0})$ $P _ {\theta _ {0}}$-a.s. (the finite-sample counterpart of the efficient influence function $𝑯'ℐ _ {\theta}^{-1}S$ in Tsiatis (2006, Theorem 3.2) and Tsiatis (2006, Theorem 3.5)).

**Note.** Section 10.11 Cramér-Rao Bound for Functions of Parameters. Source passage: Ch_10/Ch_10.md, lines 751-751; proof lines 1258-1312; manuscript p. 208.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739) (2) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L868-L1194). Also: [`theorem_10_7`](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L752-L789)
