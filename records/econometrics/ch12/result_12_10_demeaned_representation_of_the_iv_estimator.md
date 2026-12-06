[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.10 demeaned representation of the IV estimator)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Regime.** deterministic sample algebra; just-identified IV model containing an intercept in both X and Z

**Delivers.** algebraic identity expressing the slope IV estimator in terms of demeaned variables (12.26)

**Statement.**

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{iv}} & =\left(\sum _ {i=1}^{n} Z _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i}\left(Y _ {1 i}-\bar{Y} _ {1}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(Z _ {i}-\bar{Z}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(Z _ {i}-\bar{Z}\right)\left(Y _ {1 i}-\bar{Y} _ {1}\right)\right) . \qquad (12.26)
    \end{aligned}
$$

Thus the demeaning equations for least squares carry over to the IV estimator. The coefficient estimator $\widehat{\beta} _ {\mathrm{iv}}$ is a function only of the demeaned data.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} X _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\bar{Y}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(Y _ {i}-\bar{Y}\right)\right) . \qquad (3.18)
    \end{aligned}
$$

$$
    𝒁^{\prime} \widehat{𝒆}=𝒁^{\prime} 𝒀 _ {1}-𝒁^{\prime} 𝑿\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀 _ {1}\right)=0 . \qquad (12.25)
$$

**Proof.**
Does the well-known demeaned representation for linear regression (3.18) carry over to the IV estimator? To see, write the linear projection equation in the format $Y _ {1}=X^{\prime} \beta+\alpha+e$ where $\alpha$ is the intercept and $X$ does not contain a constant. Similarly, partition the instrument as $(1, Z)$ where $Z$ does not contain a constant. We can write the IV estimator for the $i^{t h}$ equation as

$$
    Y _ {1 i}=X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{iv}}+\widehat{\alpha} _ {\mathrm{iv}}+\widehat{e} _ {i} .
$$

The orthogonality (12.25) implies the two-equation system

$$
    \begin{aligned}
    & \sum _ {i=1}^{n}\left(Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{iv}}-\widehat{\alpha} _ {\mathrm{iv}}\right)=0 \cr
    & \sum _ {i=1}^{n} Z _ {i}\left(Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{iv}}-\widehat{\alpha} _ {\mathrm{iv}}\right)=0 .
    \end{aligned}
$$

The first equation implies $\widehat{\alpha} _ {\mathrm{iv}}=\overline{Y _ {1}}-\bar{X}^{\prime} \widehat{\beta} _ {\mathrm{iv}}$. Substituting into the second equation

$$
    \sum _ {i=1}^{n} Z _ {i}\left(\left(Y _ {1 i}-\overline{Y _ {1}}\right)-\left(X _ {i}-\bar{X}\right)^{\prime} \widehat{\beta} _ {\mathrm{iv}}\right)
$$

and solving for $\widehat{\beta} _ {\mathrm{iv}}$ we find

**Note (printed slip).** In the derivation preceding (12.26), the substituted orthogonality display $\sum _ {i=1}^n Z _ i((Y _ {1i} - \overline{Y _ 1}) - (X _ i - \bar{X})'\widehat{\beta} _ {\mathrm{iv}})$ omits $\text{'}= 0$' on the right-hand side.

**Note (addendum).** Mathematical completion: Exact finite-sample hypotheses for (12.26) are $n \ge k + 1$ (where $k = \mathop{\mathrm{dim}}\nolimits(X) = \mathop{\mathrm{dim}}\nolimits(Z)$ denotes the number of *non-constant* slope regressors/instruments in the partitioned system $Y _ {1i} = \alpha + X _ {i}^{\prime}\beta + e _ {i}$ with instrument $(1, Z _ {i}^{\prime})^{\prime} \in ℝ^{1 + k}$) and nonsingularity $\det\big(\sum _ {i=1}^{n}(Z _ {i} - \bar{Z})(X _ {i} - \bar{X})^{\prime}\big) \neq 0$. Complete verification of both equalities in (12.26): (1) Since $\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{\prime} = n\bar{X}^{\prime} - n\bar{X}^{\prime} = 0$ and $\sum _ {i=1}^{n}(Y _ {1i} - \bar{Y} _ {1}) = n\bar{Y} _ {1} - n\bar{Y} _ {1} = 0$, subtracting $0 = \bar{Z}\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{\prime}$ and $0 = \bar{Z}\sum _ {i=1}^{n}(Y _ {1i} - \bar{Y} _ {1})$ gives $\sum _ {i=1}^{n}Z _ {i}(X _ {i} - \bar{X})^{\prime} = \sum _ {i=1}^{n}(Z _ {i} - \bar{Z})(X _ {i} - \bar{X})^{\prime} = 𝒁^{\prime}𝑴 _ {𝟏}𝑿$ and $\sum _ {i=1}^{n}Z _ {i}(Y _ {1i} - \bar{Y} _ {1}) = \sum _ {i=1}^{n}(Z _ {i} - \bar{Z})(Y _ {1i} - \bar{Y} _ {1}) = 𝒁^{\prime}𝑴 _ {𝟏}𝒀 _ {1}$, where $𝑴 _ {𝟏} := 𝑰 _ {n} - n^{-1}𝟏 _ {n}𝟏 _ {n}^{\prime}$ is the centering projection matrix. (2) By Schur's determinant identity (`Theorem A.1`, part 5, applied after the symmetric block permutation that moves the invertible scalar block $n$ to the lower-right corner, which leaves the determinant unchanged), the $(1 + k) \times (1 + k)$ full IV matrix $\widetilde{𝒁}^{\prime}\widetilde{𝑿} = \bigl[\substack{n\cr n\bar{Z}}\mkern4mu \substack{n\bar{X}^{\prime}\cr 𝒁^{\prime}𝑿}\bigr]$ satisfies $\det(\widetilde{𝒁}^{\prime}\widetilde{𝑿}) = n\det(𝒁^{\prime}𝑿 - n\bar{Z}\bar{X}^{\prime}) = n\det(𝒁^{\prime}𝑴 _ {𝟏}𝑿)$, so the full $(1 + k)$-dimensional IV estimator $(\widehat{\alpha} _ {\mathrm{iv}}, \widehat{\beta} _ {\mathrm{iv}}^{\prime})^{\prime}$ exists and is unique if and only if $\det(𝒁^{\prime}𝑴 _ {𝟏}𝑿) \neq 0$, in which case solving the block system yields $\widehat{\beta} _ {\mathrm{iv}} = (𝒁^{\prime}𝑴 _ {𝟏}𝑿)^{-1}(𝒁^{\prime}𝑴 _ {𝟏}𝒀 _ {1})$ and $\widehat{\alpha} _ {\mathrm{iv}} = \bar{Y} _ {1} - \bar{X}^{\prime}\widehat{\beta} _ {\mathrm{iv}}$. Dropping the constant from the instrument list while keeping it in the structural equation (or vice versa) breaks dimension/centering symmetry and invalidates (12.26).

**Note.** The algebraic derivation from the partitioned orthogonality equations precedes (12.26). Section 12.10 Demeaned Representation. Source passage: Ch_12/Ch_12.md, lines 560-567; proof lines 537-558; manuscript p. 343.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L711-L874)
