[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.7 equivalence of sum and matrix GLS expressions)

**Depends on:** Definition (11.7 systems GLS estimator), Theorem A.7

**Regime.** Deterministic sample matrix algebra with invertible m x m covariance matrix Sigma; no moment condition.

**Delivers.** Exact algebraic equality between the observation-sum GLS formula (11.16) and stacked Kronecker GLS formula (11.17).

**Statement.**
Expressions (11.16) and (11.17) are algebraically equivalent.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i}\right) . \qquad (11.16)
$$

$$
    \widehat{\beta} _ {\mathrm{gls}}=\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) 𝒀\right) \qquad (11.17)
$$

**Proof.**
To see the equivalence, observe that

$$
    \begin{aligned}
    \overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) \overline{𝑿} & =\left(\begin{array}{lll}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{cccc}
    \Sigma^{-1} & 0 & \cdots & 0 \cr
    \vdots & \Sigma^{-1} & & \vdots \cr
    0 & 0 & \cdots & \Sigma^{-1}
    \end{array}\right)\left(\begin{array}{c}
    \bar{X} _ {1} \cr
    \vdots \cr
    \bar{X} _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \Sigma^{-1} \bar{X} _ {i}
    \end{aligned}
$$

and

$$
    \begin{aligned}
    \overline{𝑿}^{\prime}\left(𝑰 _ {n} \otimes \Sigma^{-1}\right) 𝒀 & =\left(\begin{array}{ccc}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{cccc}
    \Sigma^{-1} & 0 & \cdots & 0 \cr
    \vdots & \Sigma^{-1} & & \vdots \cr
    0 & 0 & \cdots & 0^{-1}
    \end{array}\right)\left(\begin{array}{c}
    Y _ {1} \cr
    \vdots \cr
    Y _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \Sigma^{-1} Y _ {i} .
    \end{aligned}
$$

**Note (printed slip).** In the second block-diagonal matrix of the derivation, the lower-right block is printed as $0^{-1}$; read $\Sigma^{-1}$.

**Note (addendum).** Mathematical completion: Assume deterministically that $\Sigma \in ℝ^{m \times m}$ is nonsingular and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \in ℝ^{\bar{k} \times \bar{k}}$ is nonsingular (when ${\Sigma \gt 0}$ is symmetric positive definite, nonsingularity of $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ is equivalent to $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$; for an indefinite nonsingular $\Sigma$, however, $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ can be singular even when $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$). By `Definition (A.21 Kronecker product)`, $𝑰 _ {n} \otimes \Sigma^{-1} = \mathop{\mathrm{diag}}\nolimits(\Sigma^{-1}, \dots, \Sigma^{-1})$ consists of $n$ diagonal $m \times m$ blocks equal to $\Sigma^{-1}$ (correcting $0^{-1}$ to $\Sigma^{-1}$ in the second display), so partitioned multiplication of $\overline{𝑿}^{\prime} = [\bar{X} _ {1}^{\prime}, \dots, \bar{X} _ {n}^{\prime}]$ with $𝑰 _ {n} \otimes \Sigma^{-1}$ yields $[\bar{X} _ {1}^{\prime}\Sigma^{-1}, \dots, \bar{X} _ {n}^{\prime}\Sigma^{-1}]$, whose right-multiplications by $\overline{𝑿}$ and $𝒀$ equal $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}$ and $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}Y _ {i}$, respectively.

**Note.** Section 11.7 expands both Kronecker quadratic forms immediately after asserting the equivalence. Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 456-456; proof lines 457-493; manuscript p. 314.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2702-L2741)
