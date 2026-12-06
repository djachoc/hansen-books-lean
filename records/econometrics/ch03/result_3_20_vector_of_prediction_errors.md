[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.20 vector of prediction errors)

**Depends on:** Theorem 3.7, Definition (3.19 leverage value), Definition (3.8 fitted value and residual)

**Regime.** Deterministic leave-one-out regression for which the diagonal correction is invertible.

**Delivers.** Vector representation of all deleted-observation prediction errors as scaled full-sample residuals.

**Statement.**
Then (3.44) is equivalent to

$$
    \widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆} . \qquad (3.45)
$$

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

**Proof.**
To write (3.44) in vector notation, define

$$
    \begin{aligned}
    𝑴^{\ast} & =\left(𝑰 _ {n}-\mathop{\mathrm{diag}}\nolimits\left\lbrace h _ {11}, . ., h _ {n n}\right\rbrace\right)^{-1} \cr
    & =\mathop{\mathrm{diag}}\nolimits\left\lbrace\left(1-h _ {11}\right)^{-1}, . .,\left(1-h _ {n n}\right)^{-1}\right\rbrace .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of $𝑴^{\ast} = (𝑰 _ {n} - \mathop{\mathrm{diag}}\nolimits\lbrace h _ {11}, \dots, h _ {nn}\rbrace)^{-1}$ and (3.45) across all $n$ observations simultaneously requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ (`Definition (3.19 maximum leverage)`), since $\det(𝑰 _ {n} - \mathop{\mathrm{diag}}\nolimits\lbrace h _ {11}, \dots, h _ {nn}\rbrace) = \prod _ {i=1}^{n}(1 - h _ {ii}) \gt 0 \iff h _ {ii} \lt 1$ for every $i = 1, \dots, n$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for every $i = 1, \dots, n$ by `Theorem 3.7`). Combining (3.45) with (3.24) gives $\widetilde{𝒆} = 𝑴^{\ast}𝑴𝒆$, which is invariant to $\beta$ in $𝒀 = 𝑿\beta + 𝒆$ (note $𝑴^{\ast}𝑴$ is never idempotent for $k \ge 1$, since $\mathop{\mathrm{tr}}\nolimits(𝑴^{\ast}𝑴) = \sum _ {i=1}^{n}(1 - h _ {ii})^{-1}(1 - h _ {ii}) = n \ne n - k = \mathop{\mathrm{rank}}\nolimits(𝑴^{\ast}𝑴)$, and, writing $m _ {i j}$ for the $(i, j)$ entry of $𝑴$, it is symmetric if and only if $m _ {i j}(h _ {i i} - h _ {j j}) = 0$ for all $i, j$, as under equal leverages or for group-dummy regressors with unequal group sizes).

**Note.** Section 3.20 defines the diagonal matrix of the scalar corrections in (3.44) immediately before the vector identity. The diagonal matrix in the argument has entries equal to the reciprocals of one minus each leverage. Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1134-1138; proof lines 1125-1132; manuscript p. 84.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1563-L1570)
