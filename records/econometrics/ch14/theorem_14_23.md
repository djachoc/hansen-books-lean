[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.23

**Depends on:** Definition 14.2, Definition 14.3, Definition (14.7 ergodicity), Definition (14.18 infinite-order autoregressive representation and polynomial roots), Definition (14.25 AR(p) process and companion matrix), Theorem 15.6, Theorem A.1

**Regime.** AR(p) process (14.38) with strictly stationary and ergodic white noise e_t, E&#124;e_t&#124; < infty, and all roots of alpha(z) outside the unit circle (&#124;r_j&#124; > 1)

**Delivers.** absolute convergence, strict stationarity, and ergodicity of Y_t

**Statement.**
**Theorem 14.23** If $𝔼\left\vert e _ {t}\right\vert\lt\infty$ and all roots of $\alpha(z)$ lie outside the unit circle then the AR(p) process (14.38) is absolutely convergent, strictly stationary, and ergodic.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

$$
    \alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} . \qquad (14.39)
$$

$$
    𝑨=\left(\begin{array}{ccccc}
    \alpha _ {1} & \alpha _ {2} & \cdots & \alpha _ {p-1} & \alpha _ {p} \cr
    1 & 0 & \cdots & 0 & 0 \cr
    0 & 1 & \cdots & 0 & 0 \cr
    \vdots & \vdots & \ddots & \vdots & \vdots \cr
    0 & 0 & \cdots & 1 & 0
    \end{array}\right) . \qquad (14.40)
$$

**Proof.**
To complete the proof we need to establish that the eigenvalues $\lambda _ {j}$ of $𝑨$ defined in (14.40) equal the reciprocals of the roots $r _ {j}$ of the autoregressive polynomial $\alpha(z)$ of (14.39). Our goal is therefore to show that if $\lambda$ satisfies $\mathop{\mathrm{det}}\nolimits\left(𝑨-𝑰 _ {p} \lambda\right)=0$ then it satisfies $\alpha(1 / \lambda)=0$.

Notice that

$$
    𝑨-𝑰 _ {p} \lambda=\left(\begin{array}{cc}
    -\lambda+\alpha _ {1} & \tilde{\alpha}^{\prime} \cr
    a & 𝑩
    \end{array}\right)
$$

where $\widetilde{\alpha}^{\prime}=\left(\alpha _ {2}, \ldots, \alpha _ {p}\right), a^{\prime}=(1,0, \ldots, 0)$, and $𝑩$ is a lower-diagonal matrix with $-\lambda$ on the diagonal and 1 immediately below the diagonal. Notice that $\mathop{\mathrm{det}}\nolimits(𝑩)=(-\lambda)^{p-1}$ and by direct calculation

$$
    𝑩^{-1}=-\left(\begin{array}{ccccc}
    \lambda^{-1} & 0 & \cdots & 0 & 0 \cr
    \lambda^{-2} & \lambda^{-1} & \cdots & 0 & 0 \cr
    \lambda^{-3} & \lambda^{-2} & \cdots & 0 & 0 \cr
    \vdots & \vdots & \ddots & \vdots & \vdots \cr
    \lambda^{-p+1} & \lambda^{-p+2} & \cdots & \lambda^{-2} & \lambda^{-1}
    \end{array}\right) .
$$

Using the properties of the determinant (Theorem A.1.5)

$$
    \begin{aligned}
    \mathop{\mathrm{det}}\nolimits\left(𝑨-𝑰 _ {p} \lambda\right) & =\mathop{\mathrm{det}}\nolimits\left(\begin{array}{cc}
    -\lambda+\alpha _ {1} & \tilde{\alpha}^{\prime} \cr
    a & 𝑩
    \end{array}\right) \cr
    & =\mathop{\mathrm{det}}\nolimits(𝑩)\left(-\lambda+\alpha _ {1}-\widetilde{\alpha}^{\prime} 𝑩^{-1} a\right) \cr
    & =(-\lambda)^{p}\left(1-\alpha _ {1} \lambda^{-1}-\alpha _ {2} \lambda^{-2}-\alpha _ {3} \lambda^{-3}-\cdots-\alpha _ {p} \lambda^{-p}\right) \cr
    & =(-\lambda)^{p} \alpha(1 / \lambda) .
    \end{aligned}
$$

Thus if $\lambda$ satisfies $\mathop{\mathrm{det}}\nolimits\left(𝑨-𝑰 _ {p} \lambda\right)=0$ then $\alpha(1 / \lambda)=0$ as required.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.23): Note one exact edge case in the printed proof on p. 475: writing $z = \lambda^{-1}$ assumes ${\lambda \ne 0}$! If $\alpha _ p = 0$ (so the true degree of $\alpha(z)$ is $d \lt p$), then $\det(𝑨) = (-1)^{p-1}\alpha _ p = 0$, so $\lambda = 0$ IS an eigenvalue of $𝑨$ for which $\lambda^{-1}$ is undefined. Handling $\lambda = 0$ makes the equivalence completely general for arbitrary $(\alpha _ 1, \dots, \alpha _ p) \in ℝ^p$: By `Definition (14.25 AR(p) process and companion matrix)`, for every $\lambda \in ℂ \setminus \lbrace0\rbrace$ and $z := \lambda^{-1} \in ℂ \setminus \lbrace0\rbrace$, $\det(\lambda 𝑰 _ p - 𝑨) = \lambda^p \det(𝑰 _ p - 𝑨\lambda^{-1}) = \lambda^p \alpha(z)$, while $\alpha(0) = 1 \ne 0$ so $z = 0$ is never a root of $\alpha(z) = 0$. ($\Rightarrow$) Suppose every eigenvalue $\lambda$ of $𝑨$ satisfies ${\vert\lambda\vert \lt 1}$. For any root $z \in ℂ$ of $\alpha(z) = 0$, since $\alpha(0) = 1 \ne 0$ we have $z \ne 0$, so $\lambda := z^{-1} \ne 0$ satisfies $\det(\lambda 𝑰 _ p - 𝑨) = \lambda^p \alpha(z) = 0$; hence $\lambda$ is an eigenvalue of $𝑨$, so $\vert z^{-1}\vert = \vert\lambda\vert \lt 1$, i.e., $\vert z\vert \gt 1$. ($\Leftarrow$) Conversely, suppose every complex root $z$ of $\alpha(z) = 0$ satisfies $\vert z\vert \gt 1$. Let $\lambda \in ℂ$ be any eigenvalue of $𝑨$ ($\det(\lambda 𝑰 _ p - 𝑨) = 0$). If $\lambda = 0$, then $\vert\lambda\vert = 0 \lt 1$ holds automatically! If ${\lambda \ne 0}$, then $z := \lambda^{-1} \ne 0$ satisfies $\alpha(z) = \lambda^{-p}\det(\lambda 𝑰 _ p - 𝑨) = 0$, so $\vert z\vert \gt 1$ and therefore $\vert\lambda\vert = \vert z\vert^{-1} \lt 1$.

**Note.** Section 14.25 reduces (14.38) to the companion VAR(1) system with matrix (14.40) and invokes Theorem 15.6; Section 14.47 proves that the eigenvalues of A equal the reciprocals of the roots of alpha(z). Section 14.25 AR(p) Processes. Source passage: Ch_14/Ch_14.md, lines 1117-1117; proof lines 2570-2607; manuscript p. 474.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ARCompanion.lean#L113-L129)
