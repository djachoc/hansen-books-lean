[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.13

**Depends on:** Definition 5.5, Theorem 5.11

**Regime.** Jointly normal subvectors with zero cross-covariance. No additional moment condition is stated.

**Delivers.** Independence of the subvectors.

**Statement.**
**Theorem 5.13** If $(X, Y)$ are multivariate normal with $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$ then $X$ and $Y$ are independent.

**Proof.**
The fact that $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$ means that $\Sigma$ is block diagonal

$$
    \Sigma=\left[\begin{array}{cc}
    \Sigma _ {X} & 0 \cr
    0 & \Sigma _ {Y}
    \end{array}\right] .
$$

This means that $\Sigma^{-1}=\mathop{\mathrm{diag}}\nolimits\left\lbrace\Sigma _ {X}^{-1}, \Sigma _ {Y}^{-1}\right\rbrace$ and $\mathop{\mathrm{det}}\nolimits(\Sigma)=\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {X}\right) \mathop{\mathrm{det}}\nolimits\left(\Sigma _ {Y}\right)$. Hence

$$
    \begin{aligned}
    f(x, y) & =\frac{1}{(2 \pi)^{m / 2}\left(\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {X}\right) \mathop{\mathrm{det}}\nolimits\left(\Sigma _ {Y}\right)\right)^{1 / 2}} \exp \left(-\frac{\left(x-\mu _ {X}, y-\mu _ {Y}\right)^{\prime} \mathop{\mathrm{diag}}\nolimits\left\lbrace\Sigma _ {X}^{-1}, \Sigma _ {Y}^{-1}\right\rbrace\left(x-\mu _ {X}, y-\mu _ {Y}\right)}{2}\right) \cr
    & =\frac{1}{(2 \pi)^{m _ {x} / 2}\left(\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {X}\right)\right)^{1 / 2}} \exp \left(-\frac{\left(x-\mu _ {X}\right)^{\prime} \Sigma _ {X}^{-1}\left(x-\mu _ {Y}\right)}{2}\right) \cr
    & \times \frac{1}{(2 \pi)^{m _ {y} / 2}\left(\mathop{\mathrm{det}}\nolimits\left(\Sigma _ {Y}\right)\right)^{1 / 2}} \exp \left(-\frac{\left(y-\mu _ {Y}\right)^{\prime} \Sigma _ {Y}^{-1}\left(y-\mu _ {Y}\right)}{2}\right)
    \end{aligned}
$$

which is the product of two multivariate normal densities. Since the joint PDF factors, the random vectors $X$ and $Y$ are independent.

**Note (printed slip).** The second line of the display for $f(x,y)$ in the proof prints the quadratic form as $(x-\mu _ {X})^{\prime}\Sigma _ {X}^{-1}(x-\mu _ {Y})$. Read $(x-\mu _ {X})^{\prime}\Sigma _ {X}^{-1}(x-\mu _ {X})$.

**Note (addendum).** Mathematical completion: In the second line of the printed proof display, $(x - \mu _ {X})'\Sigma _ {X}^{-1}(x - \mu _ {Y})$ is a typo for $(x - \mu _ {X})'\Sigma _ {X}^{-1}(x - \mu _ {X})$. Beyond that typo, two critical points are needed for Lean-4 formalization (`hansen_2022_econometrics :: Theorem 5.3`): (1) *General positive semidefinite case (singular* $\Sigma _ {X}$ *or* $\Sigma _ {Y}$): The printed proof inverts $\Sigma _ {X}$ and $\Sigma _ {Y}$, implicitly assuming $\Sigma _ {X} \gt 0$ and $\Sigma _ {Y} \gt 0$, yet the theorem holds for *all* jointly multivariate normal $(X', Y')' \in ℝ^{m _ {x} + m _ {y}}$ with $\Sigma _ {X} \ge 0$, $\Sigma _ {Y} \ge 0$, and $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝟎$—and `Theorem 5.16` (e.g., when $Y = X$), `Result (6.19 independence of residuals and sample mean)`, and `hansen_2022_econometrics :: Theorem 5.6` ($\widehat{\beta} \perp \widehat{𝒆} \mid 𝑿$ where $\mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿] = \sigma^{2}𝑴$ has rank $n - k \lt n$) invoke `Theorem 5.13` precisely when a covariance block is singular! For general $\Sigma = \mathop{\mathrm{diag}}\nolimits(\Sigma _ {X}, \Sigma _ {Y}) \ge 0$, at every $(t, s) \in ℝ^{m _ {x}} \times ℝ^{m _ {y}}$ the joint characteristic function (Gupta and Nagar (1999, Theorem 2.3.14); Gupta and Nagar (1999, Theorem 2.4.1)) and MGF (`Theorem 5.14`) factor as $\varphi _ {X,Y}(t, s) = \exp\bigl(it'\mu _ {X} + is'\mu _ {Y} - \frac{1}{2}(t'\Sigma _ {X}t + s'\Sigma _ {Y}s)\bigr) = \varphi _ {X}(t)\varphi _ {Y}(s)$, so $ℙ _ {X,Y} = ℙ _ {X} \otimes ℙ _ {Y}$ by Fourier uniqueness on $ℝ^{m _ {x}+m _ {y}}$ (conversely, $X \perp Y \implies \mathop{\mathrm{cov}}\nolimits(X, Y) = 𝟎$ by Fubini's theorem, `Theorem A.23`). (2) *Joint vs. marginal normality*: Joint normality of $(X', Y')'$ is indispensable; marginal normality $X \sim \mathrm{N}(0, 1)$ and $Y \sim \mathrm{N}(0, 1)$ with $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ fails to imply independence, as shown by taking $X \sim \mathrm{N}(0, 1)$, an independent Rademacher sign $W \in \lbrace-1, +1\rbrace$ with $ℙ(W = \pm 1) = 1/2$, and $Y = WX \sim \mathrm{N}(0, 1)$, where $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[W]𝔼[X^{2}] = 0$ yet $\vert Y\vert = \vert X\vert$ almost surely.

**Note.** Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 236-236; proof lines 504-523; manuscript p. 118.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L226-L234). Also: [`theorem_5_13_euclidean`](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L236-L251)
