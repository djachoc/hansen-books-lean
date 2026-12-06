[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 6 of 9

### Theorem 14.22

**Depends on:** Definition 14.2, Definition 14.3, Definition (14.7 ergodicity), Definition (14.24 AR(2) process and companion VAR(1) form), Theorem 15.6

**Regime.** AR(2) process (14.31) with strictly stationary and ergodic white noise e_t, E&#124;e_t&#124; < infty, and eigenvalues &#124;lambda_j&#124; < 1 in (14.34) (equivalently (14.35)-(14.37))

**Delivers.** absolute convergence, strict stationarity, and ergodicity of Y_t, and equivalence of &#124;lambda_j&#124; < 1 with the triangle inequalities (14.35)-(14.37)

**Statement.**
**Theorem 14.22** If $𝔼\left\vert e _ {t}\right\vert\lt\infty$ and $\left\vert\lambda _ {j}\right\vert\lt1$ for $\lambda _ {j}$ defined in (14.34), or equivalently if the inequalities (14.35)-(14.37) hold, then the AR(2) process (14.31) is absolutely convergent, strictly stationary, and ergodic.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+e _ {t} \qquad (14.31)
$$

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

$$
    \lambda _ {j}=\frac{\alpha _ {1} \pm \sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2} . \qquad (14.34)
$$

$$
    \begin{aligned}
    \alpha _ {1}+\alpha _ {2} & \lt1  \qquad (14.35)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2}-\alpha _ {1} & \lt1  \qquad (14.36)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2} & \gt-1 . \qquad (14.37)
    \end{aligned}
$$

**Proof.**
In the text we showed that $\left\vert\lambda _ {j}\right\vert\lt1$ is sufficient for $Y _ {t}$ to be strictly stationary and ergodic. We now verify that $\left\vert\lambda _ {j}\right\vert\lt1$ is equivalent to (14.35)-(14.37). The roots $\lambda _ {j}$ are defined in (14.34). Consider separately the cases of real roots and complex roots.

Suppose that the roots are real, which occurs when $\alpha _ {1}^{2}+4 \alpha _ {2} \geq 0$. Then $\left\vert\lambda _ {j}\right\vert\lt1$ iff $\left\vert\alpha _ {1}\right\vert\lt2$ and

$$
    \frac{\alpha _ {1}+\sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2}\lt1 \quad \text { and } \quad-1\lt\frac{\alpha _ {1}-\sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2} .
$$

Equivalently, this holds iff

$$
    \alpha _ {1}^{2}+4 \alpha _ {2}\lt\left(2-\alpha _ {1}\right)^{2}=4-4 \alpha _ {1}+\alpha _ {1}^{2} \quad \text { and } \quad \alpha _ {1}^{2}+4 \alpha _ {2}\lt\left(2+\alpha _ {1}\right)^{2}=4+4 \alpha _ {1}+\alpha _ {1}^{2}
$$

or equivalently iff

$$
    \alpha _ {2}\lt1-\alpha _ {1} \quad \text { and } \quad \alpha _ {2}\lt1+\alpha _ {1}
$$

which are (14.35) and (14.36). $\alpha _ {1}^{2}+4 \alpha _ {2} \geq 0$ and $\left\vert\alpha _ {1}\right\vert\lt2$ imply $\alpha _ {2} \geq-\alpha _ {1}^{2} / 4 \geq-1$, which is (14.37).

Now suppose the roots are complex, which occurs when $\alpha _ {1}^{2}+4 \alpha _ {2}\lt0$. The squared modulus of the roots $\lambda _ {j}=\left(\alpha _ {1} \pm \sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}\right) / 2$ are

$$
    \left\vert\lambda _ {j}\right\vert^{2}=\left(\frac{\alpha _ {1}}{2}\right)^{2}-\left(\frac{\sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2}\right)^{2}=-\alpha _ {2} .
$$

Thus the requirement $\left\vert\lambda _ {j}\right\vert\lt1$ is satisfied iff $\alpha _ {2}\gt-1$, which is (14.37). $\alpha _ {1}^{2}+4 \alpha _ {2}\lt0$ and $\alpha _ {2}\gt-1$ imply $\alpha _ {1}^{2}\lt$ $-4 \alpha _ {2}\lt4$, so $\left\vert\alpha _ {1}\right\vert\lt2 . \alpha _ {1}^{2}+4 \alpha _ {2}\lt0$ and $\left\vert\alpha _ {1}\right\vert\lt2$ imply $\alpha _ {1}+\alpha _ {2}\lt\alpha _ {1}-\alpha _ {1}^{2} / 4\lt1$ and $\alpha _ {2}-\alpha _ {1}\lt-\alpha _ {1}^{2} / 4-\alpha _ {1}\lt1$ which are (14.35) and (14.36).

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.22): Assume $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\vert e _ t\vert \lt \infty$. `Theorem 14.22` is the $p = 2$ specialization of `Theorem 14.23` and `Theorem 14.24` combined with the Schur-Cohn stability triangle equivalence: the polynomial $\alpha(z) = 1 - \alpha _ 1 z - \alpha _ 2 z^2$ ($\alpha _ 1, \alpha _ 2 \in ℝ$) is nonzero on the closed unit disk $\lbrace z \in ℂ : \vert z\vert \le 1\rbrace$ (equivalently, all eigenvalues of

$$
    𝑨 = \begin{pmatrix} \alpha _ 1 & \alpha _ 2 \cr 1 & 0 \end{pmatrix} ,
$$

i.e., roots of $P(\lambda) := \lambda^2 - \alpha _ 1\lambda - \alpha _ 2 = 0$, satisfy $\vert\lambda _ 1\vert \lt 1$ and $\vert\lambda _ 2\vert \lt 1$) *if and only if* (14.35)–(14.37) hold: $\alpha _ 1 + \alpha _ 2 \lt 1$, $\alpha _ 2 - \alpha _ 1 \lt 1$, and $\alpha _ 2 \gt -1$ (Hamilton (1994, Section 1.2)). *Complete proof of the Schur-Cohn triangle equivalence*: Notice that (14.35)–(14.37) may be written compactly as $P(1) = 1 - \alpha _ 1 - \alpha _ 2 \gt 0$, $P(-1) = 1 + \alpha _ 1 - \alpha _ 2 \gt 0$, and $\lambda _ 1\lambda _ 2 = -\alpha _ 2 \lt 1$ (along with $\vert\alpha _ 1\vert \lt 1 - \alpha _ 2 \lt 2$, so the midpoint $\frac{\alpha _ 1}{2} \in (-1, 1){}$). ($\Rightarrow$) Suppose $\vert\lambda _ 1\vert \lt 1$ and $\vert\lambda _ 2\vert \lt 1$. Then $-\alpha _ 2 = \lambda _ 1\lambda _ 2$: whether $\lambda _ 1, \lambda _ 2$ are real or complex conjugates ($\lambda _ 2 = \bar{\lambda} _ 1$), $\vert\alpha _ 2\vert = \vert\lambda _ 1\vert\vert\lambda _ 2\vert \lt 1$, so $\alpha _ 2 \gt -1$ (14.37). Also $P(1) = (1 - \lambda _ 1)(1 - \lambda _ 2)$: if $\lambda _ 1, \lambda _ 2 \in (-1, 1)$ are real, $(1 - \lambda _ 1)(1 - \lambda _ 2) \gt 0$ and $P(-1) = (-1 - \lambda _ 1)(-1 - \lambda _ 2) = (1 + \lambda _ 1)(1 + \lambda _ 2) \gt 0$; if $\lambda _ 2 = \bar{\lambda} _ 1$, $P(1) = \vert1 - \lambda _ 1\vert^2 \gt 0$ and $P(-1) = \vert1 + \lambda _ 1\vert^2 \gt 0$, establishing (14.35) $\alpha _ 1 + \alpha _ 2 \lt 1$ and (14.36) $\alpha _ 2 - \alpha _ 1 \lt 1$. ($\Leftarrow$) Conversely, assume $P(1) \gt 0$, $P(-1) \gt 0$, and $-\alpha _ 2 \lt 1$. Adding $P(1) \gt 0$ and $P(-1) \gt 0$ gives $2(1 - \alpha _ 2) \gt 0$, so $\alpha _ 2 \lt 1$; combined with $\alpha _ 2 \gt -1$, we have $\vert\alpha _ 2\vert \lt 1$. Subtracting/comparing gives $\vert\alpha _ 1\vert \lt 1 - \alpha _ 2 \lt 2$, so the vertex of the upward-opening parabola $P(\lambda)$ lies at $\lambda _ \ast := \alpha _ 1/2 \in (-1, 1)$. Case 1 ($\Delta = \alpha _ 1^2 + 4\alpha _ 2 \lt 0$): $\lambda _ 1, \lambda _ 2 = \bar{\lambda} _ 1$ are complex conjugates, so $\vert\lambda _ 1\vert^2 = \vert\lambda _ 2\vert^2 = \lambda _ 1\lambda _ 2 = -\alpha _ 2 \lt 1$, giving $\vert\lambda _ 1\vert = \vert\lambda _ 2\vert \lt 1$. Case 2 (${\Delta \ge 0}$): $\lambda _ 1 \le \lambda _ 2$ are real roots of the convex quadratic $P(\lambda)$ whose vertex $\lambda _ \ast \in (-1, 1)$ satisfies $P(\lambda _ \ast) = -\Delta/4 \le 0$ while $P(-1) \gt 0$ and $P(1) \gt 0$; by the Intermediate Value Theorem and strict monotonicity away from $\lambda _ \ast$, both real roots must lie strictly inside $(-1, 1)$! Uniqueness and causal representation then follow directly from `Theorem 14.24`.

**Note.** Sufficiency of &#124;lambda_j&#124; < 1 via the companion VAR(1) system (14.33) and Theorem 15.6 is established in Section 14.24; the proof in Section 14.47 verifies the equivalence of &#124;lambda_j&#124; < 1 with (14.35)-(14.37). Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 1070-1070; proof lines 2540-2568; manuscript p. 473.

**Note (references).** (1) Hamilton, James D. (1994) *Time Series Analysis*, Princeton University Press. · [DOI 10.1515/9780691218632](https://doi.org/10.1515/9780691218632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AR2Stability.lean#L100-L122)

---

### Definition (14.25 AR(p) process and companion matrix)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity), Definition (14.18 infinite-order autoregressive representation and polynomial roots)

**Statement.**
The **p**$^{t h}$**-order autoregressive process**, denoted **AR(p)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process.

Using the lag operator,

$$
    Y _ {t}-\alpha _ {1} \mathrm{\nobreakspace L} Y _ {t}-\alpha _ {2} \mathrm{\nobreakspace L}^{2} Y _ {t}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} Y _ {t}=\alpha _ {0}+e _ {t},
$$

or $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+e _ {t}$ where

$$
    \alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} . \qquad (14.39)
$$

We call $\alpha(z)$ the autoregressive polynomial of $Y _ {t}$.

We find conditions for the stationarity of $Y _ {t}$ by a technique similar to that used for the AR(2) process. Set $\widetilde{Y} _ {t}=\left(Y _ {t}, Y _ {t-1}, \ldots, Y _ {t-p+1}\right)^{\prime}$ and $\widetilde{e} _ {t}=\left(a _ {0}+e _ {t}, 0, \ldots, 0\right)^{\prime}$. Equation (14.38) implies that $\widetilde{Y} _ {t}$ satisfies the VAR(1) equation (14.33) with

$$
    𝑨=\left(\begin{array}{ccccc}
    \alpha _ {1} & \alpha _ {2} & \cdots & \alpha _ {p-1} & \alpha _ {p} \cr
    1 & 0 & \cdots & 0 & 0 \cr
    0 & 1 & \cdots & 0 & 0 \cr
    \vdots & \vdots & \ddots & \vdots & \vdots \cr
    0 & 0 & \cdots & 1 & 0
    \end{array}\right) . \qquad (14.40)
$$

As shown in the proof of Theorem 14.23 below, the eigenvalues $\lambda _ {j}$ of $𝑨$ are the reciprocals of the roots $r _ {j}$ of the autoregressive polynomial (14.39). The roots $r _ {j}$ are the solutions to $\alpha\left(r _ {j}\right)=0$. Theorem 15.6 shows that stationarity of $\widetilde{Y} _ {t}$ holds if the eigenvalues $\lambda _ {j}$ are less than one in absolute value, or equivalently when the roots $r _ {j}$ are greater than one in absolute value. For complex numbers the equation $\vert z\vert=1$ defines the **unit circle** (the circle with radius of unity). We therefore say that $\text{"}z$ lies outside the unit circle" if $\vert z\vert\gt1$.

**Referenced equations:**

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

**Note (printed slip).** The companion innovation vector prints Latin italic $a _ {0}$ in $\widetilde{e} _ {t}=(a _ {0}+e _ {t},0,\ldots,0)^{\prime}$; read $\alpha _ {0}$, the intercept of (14.38).

**Note (addendum).** Mathematical completion: To verify the fundamental companion-matrix determinant identities in Lean 4 (`Matrix.charpoly` in `Mathlib`; Horn and Johnson (2012, Section 3.3.2), Lütkepohl (2005, Equation 2.1.9)), let $𝑨 \in ℝ^{p \times p}$ be (14.40) and prove by induction on $p \ge 1$ that $\det(𝑰 _ p - 𝑨z) = 1 - \alpha _ 1 z - \cdots - \alpha _ p z^p = \alpha(z)$ for all $z \in ℂ$. For $p = 1$, $\det(1 - \alpha _ 1 z) = 1 - \alpha _ 1 z$. For $p \ge 2$, expand $\det(𝑰 _ p - 𝑨z)$ by cofactors along the last column: the $(1, p)$ entry is $-\alpha _ p z$, whose $(1, p)$ minor is lower-triangular with diagonal $(-z, -z, \dots, -z) \in ℂ^{p-1}$ and determinant $(-z)^{p-1}$, contributing $(-1)^{1+p}(-\alpha _ p z)(-z)^{p-1} = -\alpha _ p z^p$; the $(p, p)$ entry is ${1}$, whose $(p, p)$ minor is $𝑰 _ {p-1} - 𝑨 _ {[1:p-1]}z$ with determinant $1 - \alpha _ 1 z - \cdots - \alpha _ {p-1}z^{p-1}$ by the inductive hypothesis; all other entries in column $p$ are ${0}$, summing to $\alpha(z)$. Substituting $z = \lambda^{-1}$ for ${\lambda \ne 0}$ and multiplying by $\lambda^p$ (and extending to $\lambda = 0$ by polynomial continuity) yields the characteristic polynomial $\det(\lambda 𝑰 _ p - 𝑨) = \lambda^p - \alpha _ 1 \lambda^{p-1} - \cdots - \alpha _ p$.

**Note.** Section 14.25 AR(p) Processes. Source passage: Ch_14/Ch_14.md, lines 1081-1115; manuscript p. 474.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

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

---

### Theorem 14.24

**Depends on:** Definition (14.18 infinite-order autoregressive representation and polynomial roots), Definition (14.22 invertible lag polynomial), Definition (14.25 AR(p) process and companion matrix), Theorem 14.20, Result (Triangle Inequality B.1), hansen_2022_probabilitystatistics :: Theorem 1.10, hansen_2022_probabilitystatistics :: Theorem A.3

**Regime.** autoregressive polynomial alpha(z) = 1 - alpha_1 z - ... - alpha_p z^p with all roots r_j satisfying &#124;r_j&#124; > 1

**Delivers.** invertibility b(z) = alpha(z)^{-1} = sum\_{j=0}^infty b_j z^j with geometric-polynomial bound &#124;b_j&#124; <= (j+1)^p lambda^j and sum\_{j=0}^infty &#124;b_j&#124; < infty

**Statement.**
**Theorem 14.24** If all roots $r _ {j}$ of the autoregressive polynomial $\alpha(z)$ satisfy $\left\vert r _ {j}\right\vert\gt1$ then (14.41) holds with $\left\vert b _ {j}\right\vert \leq(j+1)^{p} \lambda^{j}$ and $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\lt\infty$ where $\lambda=\max _ {1 \leq j \leq p}\left\vert r _ {j}^{-1}\right\vert\lt1$.

**Referenced equations:**

$$
    \alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} . \qquad (14.39)
$$

$$
    b(z)=\alpha(z)^{-1}=\sum _ {j=0}^{\infty} b _ {j} z^{j} \qquad (14.41)
$$

**Proof.**
By the Fundamental Theorem of Algebra we can factor the autoregressive polynomial as $\alpha(z)=\prod _ {\ell=1}^{p}\left(1-\lambda _ {\ell} z\right)$ where $\lambda _ {\ell}=r _ {\ell}^{-1}$. By assumption $\left\vert\lambda _ {\ell}\right\vert\lt1$. Inverting the autoregressive polynomial we obtain

$$
    \begin{aligned}
    \alpha(z)^{-1} & =\prod _ {\ell=1}^{p}\left(1-\lambda _ {\ell} z\right)^{-1} \cr
    & =\prod _ {\ell=1}^{p}\left(\sum _ {j=0}^{\infty} \mkern0mu \lambda _ {\ell}^{j} z^{j}\right) \cr
    & =\sum _ {j=0}^{\infty}\left(\sum _ {i _ {1}+\cdots+i _ {p}=j} \lambda _ {1}^{i _ {1}} \cdots \lambda _ {p}^{i _ {p}}\right) z^{j} \cr
    & =\sum _ {j=0}^{\infty} b _ {j} z^{j}
    \end{aligned}
$$

with $b _ {j}=\sum _ {i _ {1}+\cdots+i _ {p}=j} \lambda _ {1}^{i _ {1}} \cdots \lambda _ {p}^{i _ {p}}$.

Using the triangle inequality and the stars and bars theorem (Theorem 1.10 of *Probability and Statistics for Economists*)

$$
    \begin{aligned}
    \left\vert b _ {j}\right\vert & \leq \sum _ {i _ {1}+\cdots+i _ {p}=j}\left\vert\lambda _ {1}\right\vert^{i _ {1}} \cdots\left\vert\lambda _ {p}\right\vert^{i _ {p}} \cr
    & \leq \sum _ {i _ {1}+\cdots+i _ {p}=j} \lambda^{j} \cr
    & \leq\binom{ p+j-1}{j} \lambda^{j} \cr
    & =\frac{(p+j-1)!}{(p-1)!j!} \lambda^{j} \cr
    & \leq(j+1)^{p} \lambda^{j}
    \end{aligned}
$$

as claimed. We next verify the convergence of $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert \leq \sum _ {j=0}^{\infty}(j+1)^{p} \lambda^{j}$. Note that

$$
    \lim _ {j \rightarrow \infty} \frac{(j+1)^{p} \lambda^{j}}{(j)^{p} \lambda^{j-1}}=\lambda\lt1 .
$$

By the ratio test (Theorem A.3.2 of *Probability and Statistics for Economists*) $\sum _ {j=0}^{\infty}(j+1)^{p} \lambda^{j}$ is convergent.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.24): Three technical completions make the printed proof on pp. 504–505 100% rigorous in Lean 4 (Brockwell and Davis (1991, Theorem 3.1.1), Horn and Johnson (2012, Theorem 5.6.12), Lütkepohl (2005, Proposition 2.1)): (1) *Non-diagonalizable companion matrices and* $\lambda = 0$: The printed stars-and-bars proof is complete (and gives the stated $\vert b _ j\vert \le (j+1)^p\lambda^j$); the following companion-matrix route is an alternative that gives only $\Vert 𝑨^k\Vert \le C\bar{\rho}^k$. Explicitly, writing the Jordan form $𝑨 = 𝑩\mathop{\mathrm{diag}}\nolimits(𝑱 _ j)𝑩^{-1}$ with $\text{size-}r _ j$ Jordan blocks $𝑱 _ j = \lambda _ j 𝑰 _ {r _ j} + 𝑵 _ j$ ($𝑵 _ j^{r _ j} = 𝟎$), by the binomial expansion $𝑱 _ j^k = \sum _ {s=0}^{\min(k, r _ j-1)} \binom{k}{s} \lambda _ j^{k-s} 𝑵 _ j^s$ ($k \ge 0$), letting $\rho _ \ast := \max _ {1 \le i \le p} \vert\lambda _ i\vert \lt 1$ (by `Theorem 14.23`) and choosing any $\bar{\rho} \in (\rho _ \ast, 1)$, since $\binom{k}{s} \rho _ \ast^{k-s} \bar{\rho}^{-k} \le k^{r _ j-1}(\rho _ \ast/\bar{\rho})^k \rho _ \ast^{-s} \to 0$ as $k \to \infty$ (and $𝑱 _ j^k = 𝟎$ for all $k \ge r _ j$ when $\lambda _ j = 0$!), there exists $C := \Vert 𝑩\Vert\thinspace\Vert 𝑩^{-1}\Vert\sup _ {k \ge 0} \Vert\mathop{\mathrm{diag}}\nolimits(𝑱 _ j^k)\bar{\rho}^{-k}\Vert \lt \infty$ such that $\Vert 𝑨^k\Vert \le C\bar{\rho}^k$ for all $k \ge 0$, whence $\sum _ {k=0}^\infty \Vert 𝑨^k\Vert \le \frac{C}{1 - \bar{\rho}} \lt \infty$ and $(𝑰 _ p - 𝑨)^{-1} = \sum _ {k=0}^\infty 𝑨^k$! (2) *Vector extension of `Theorem 14.3` and `Theorem 14.6`*: Because $\Vert 𝑨^k \widetilde{e} _ {t-k}\Vert \le \Vert 𝑨^k\Vert\thinspace\vert e _ {t-k}\vert$ with $𝔼\vert e _ {t-k}\vert = 𝔼\vert e _ 0\vert \lt \infty$ and $\sum _ {k=0}^\infty \Vert 𝑨^k\Vert \lt \infty$, Tonelli's theorem gives $𝔼\big[\sum _ {k=0}^\infty \Vert 𝑨^k \widetilde{e} _ {t-k}\Vert\big] \le \frac{C𝔼\vert e _ 0\vert}{1 - \bar{\rho}} \lt \infty$, so $\widetilde{Y} _ t := (𝑰 _ p - 𝑨)^{-1}\widetilde{a} + \sum _ {k=0}^\infty 𝑨^k \widetilde{e} _ {t-k}$ converges absolutely on a shift-invariant full-measure set $\Omega^\ast$ ($ℙ(\Omega^\ast) = 1$) and in $L^1(\Omega; ℝ^p)$, satisfies $\widetilde{Y} _ t = \widetilde{a} + 𝑨\widetilde{Y} _ {t-1} + \widetilde{e} _ t$ on $\Omega^\ast$, and has first coordinate $Y _ t = e _ 1'\widetilde{Y} _ t = \frac{\alpha _ 0}{1 - \alpha _ 1 - \cdots - \alpha _ p} + \sum _ {k=0}^\infty (e _ 1'𝑨^k e _ 1)e _ {t-k}$, which is strictly stationary and ergodic by `Theorem 14.6` (using $(𝑰 _ p - 𝑨)𝟏 _ p\mu = \widetilde{a}$ for $\mu = \frac{\alpha _ 0}{\alpha(1)}$ since rows $2, \dots, p$ of $(𝑰 _ p - 𝑨)𝟏 _ p$ vanish). (3) *Uniqueness among all strictly stationary solutions*: If $(\widehat{Y} _ t) _ {t \in ℤ}$ is ANY strictly stationary solution of (14.38) (even without moment assumptions on $\widehat{Y} _ t$), stacking $\widehat{Z} _ t := (\widehat{Y} _ t, \dots, \widehat{Y} _ {t-p+1})'$ gives $\widehat{Z} _ t - \widetilde{Y} _ t = 𝑨^{N+1}(\widehat{Z} _ {t-N-1} - \widetilde{Y} _ {t-N-1})$ for all $N \ge 0$; since $\Vert\widehat{Z} _ {t-N-1}\Vert + \Vert\widetilde{Y} _ {t-N-1}\Vert = O _ p(1)$ by marginal stationarity and $\Vert 𝑨^{N+1}\Vert \le C\bar{\rho}^{N+1} \to 0$, we obtain $\widehat{Z} _ t = \widetilde{Y} _ t$ $ℙ$-a.s., proving $ℙ(\forall t \in ℤ,\thinspace \widehat{Y} _ t = Y _ t) = 1$.

**Note.** Section 14.25 AR(p) Processes. Source passage: Ch_14/Ch_14.md, lines 1135-1135; proof lines 2609-2640; manuscript p. 475.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/StableLagPolynomial.lean#L115-L149). Also: [`theorem_14_24_arPoly`](../../../lean/Hansen_METRICS/Ch14/StableLagPolynomialAR.lean#L101-L130)

---

### Definition (14.26 impulse response function)

**Depends on:** Definition 14.7, Definition (14.21 infinite-order moving average process)

**Statement.**
The coefficients of the moving average representation

$$
    \begin{aligned}
    Y _ {t} & =b(\mathrm{\nobreakspace L}) e _ {t} \cr
    & =\sum _ {j=0}^{\infty} b _ {j} e _ {t-j} \cr
    & =b _ {0} e _ {t}+b _ {1} e _ {t-1}+b _ {2} e _ {t-2}+\cdots
    \end{aligned}
$$

are known among economists as the **impulse response function (IRF)**. Often the IRF is scaled by the standard deviation of $e _ {t}$. We discuss this scaling at the end of the section. In linear models the impulse response function is defined as the change in $Y _ {t+j}$ due to a shock at time $t$. This is

$$
    \frac{\partial}{\partial e _ {t}} Y _ {t+j}=b _ {j} .
$$

This means that the coefficient $b _ {j}$ can be interpreted as the magnitude of the impact of a time $t$ shock on the time $t+j$ variable. Plots of $b _ {j}$ can be used to assess the time-propagation of shocks.

As mentioned at the beginning of the section it is often desirable to scale the IRF so that it is the response to a one-deviation shock. Let $\sigma^{2}=\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]$ and define $\varepsilon _ {t}=e _ {t} / \sigma$ which has unit variance. Then the IRF at $\mathop{\mathrm{lag}}\nolimits j$ is

$$
    \mathrm{IRF} _ {j}=\frac{\partial}{\partial \varepsilon _ {t}} Y _ {t+j}=\sigma b _ {j} .
$$

**Note (addendum).** Mathematical completion: Under causal stationarity (`Theorem 14.24`) with $\sum _ {j=0}^\infty \vert b _ j\vert \lt \infty$ ($b _ j = e _ 1'𝑨^j e _ 1$, $b _ 0 = 1$), writing $Y _ {t+j} = \mu + \sum _ {k=0}^\infty b _ k e _ {t+j-k}$ gives three rigorous interpretations of $\mathop{\mathrm{IRF}}\nolimits(j) = \frac{\partial}{\partial e _ t}Y _ {t+j} = b _ j$: (i) *Pathwise partial derivative*: holding $(e _ s) _ {s \ne t}$ fixed on the full-measure absolute-convergence set $\Omega^\ast$ (`Theorem 14.24`), $Y _ {t+j}$ is an affine function of $e _ t$ with exact derivative $b _ j$; (ii) *Linear projection update*: under $e _ t \sim \mathrm{WN}(0, \sigma^2)$ with $\sigma^2 \gt 0$, $𝒫 _ t[Y _ {t+j}] - 𝒫 _ {t-1}[Y _ {t+j}] = b _ j e _ t$ in $L^2$ (`Result (15.5 impulse response equals Wold coefficient)`); (iii) *Conditional expectation response*: if $(e _ t, ℱ _ t)$ is an MDS (`Definition 14.4`), $𝔼[Y _ {t+j} \mid ℱ _ t] - 𝔼[Y _ {t+j} \mid ℱ _ {t-1}] = b _ j e _ t$ $ℙ$-a.s. Moreover, the cumulative long-run multiplier exists and equals $\sum _ {j=0}^\infty b _ j = \alpha(1)^{-1} = \frac{1}{1 - \alpha _ 1 - \cdots - \alpha _ p}$.

**Note.** Section 14.26 Impulse Response Function. Source passage: Ch_14/Ch_14.md, lines 1141-1157, 1201-1205; manuscript p. 475-476.

---

### Procedure (14.26 IRF calculation by recursion and companion matrix)

**Depends on:** Definition (14.25 AR(p) process and companion matrix), Definition (14.26 impulse response function)

**Statement.**
The first uses a simple recursion. In the linear AR(p) model, we can see that the coefficient $b _ {j}$ is the simple derivative

$$
    b _ {j}=\frac{\partial}{\partial e _ {t}} Y _ {t+j}=\frac{\partial}{\partial e _ {0}} Y _ {j}
$$

We can calculate $b _ {j}$ by generating a history and perturbing the shock $e _ {0}$. Since this calculation is unaffected by all other shocks we can simply set $e _ {t}=0$ for $t \neq 0$ and set $e _ {0}=1$. This implies the recursion

$$
    \begin{aligned}
    & b _ {0}=1 \cr
    & b _ {1}=\alpha _ {1} b _ {0} \cr
    & b _ {2}=\alpha _ {1} b _ {1}+\alpha _ {2} b _ {0} \cr
    & \vdots \cr
    & b _ {j}=\alpha _ {1} b _ {j-1}+\alpha _ {2} b _ {j-2}+\cdots+\alpha _ {p} b _ {j-p} .
    \end{aligned}
$$

This recursion is conveniently calculated by the following simulation. Set $Y _ {t}=0$ for $t \leq 0$. Set $e _ {0}=1$ and $e _ {t}=0$ for $t \geq 1$. Generate $Y _ {t}$ for $t \geq 0$ by $Y _ {t}=\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t}$. Then $Y _ {j}=b _ {j}$.

A second method uses the vector representation (14.33) of the AR(p) model with coefficient matrix (14.40). By recursion

$$
    \widetilde{Y} _ {t}=\sum _ {j=0}^{\infty} 𝑨^{j} \widetilde{e} _ {t-j} .
$$

Here, $𝑨^{j}=𝑨 \cdots 𝑨$ means the $j^{t h}$ matrix product of $𝑨$ with itself. Setting $S=(1,0, \ldots 0)^{\prime}$ we find

$$
    Y _ {t}=\sum _ {j=0}^{\infty} S^{\prime} 𝑨^{j} S e _ {t-j} .
$$

By linearity

$$
    b _ {j}=\frac{\partial}{\partial e _ {t}} Y _ {t+j}=S^{\prime} 𝑨^{j} S . \qquad (14.42)
$$

Thus the coefficient $b _ {j}$ can be calculated by forming the matrix $𝑨$, its $j$-fold product $𝑨^{j}$, and then taking the upper-left element.

**Referenced equations:**

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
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

**Note (printed slip).** The simulation recipe initializes $\text{'}Y _ {t}=0$ for $t \leq 0$' before generating $Y _ {t}$ for $t \geq 0$ with $e _ {0}=1$; read 'Set $Y _ {t}=0$ for $t \lt 0$', since at $t=0$ the recursion generates $Y _ {0}=e _ {0}=1=b _ {0}$.

**Note (addendum).** Mathematical completion: Verify rigorously why both methods in Section 14.26 produce the identical impulse response sequence $(b _ j) _ {j \ge 0}$ of $Y _ t = \mu + \sum _ {j=0}^\infty b _ j e _ {t-j}$ under `Theorem 14.24` (Lütkepohl (2005, Proposition 2.1)): (1) From `Theorem 14.24`, $Y _ t - \mu = \sum _ {j=0}^\infty (e _ 1'𝑨^j e _ 1)e _ {t-j}$, so $b _ j = [𝑨^j] _ {1,1}$ for all $j \ge 0$ (Method 2), with $b _ 0 = [𝑰 _ p] _ {1,1} = 1$. (2) By the resolvent power-series identity on $\vert z\vert \le 1$, $\sum _ {j=0}^\infty 𝑨^j z^j = (𝑰 _ p - 𝑨z)^{-1}$; using Cramer's rule and `Definition (14.25 AR(p) process and companion matrix)`, the $(1, 1)$ cofactor of $𝑰 _ p - 𝑨z$ is $\det(𝑰 _ {p-1}) = 1$ (the submatrix after deleting row 1 and column 1 has ${1}$'s on the diagonal, $-z$'s on the subdiagonal, and ${0}$'s above the diagonal!), so $e _ 1'(𝑰 _ p - 𝑨z)^{-1}e _ 1 = \frac{1}{\det(𝑰 _ p - 𝑨z)} = \frac{1}{\alpha(z)}$! Multiplying $\big(\sum _ {j=0}^\infty b _ j z^j\big)\big(1 - \sum _ {\ell=1}^p \alpha _ \ell z^\ell\big) = 1$ and equating coefficients of $z^j$ ($j \ge 1$, setting $b _ k := 0$ for $k \lt 0$) yields $b _ j = \sum _ {\ell=1}^{\min(j, p)} \alpha _ \ell b _ {j-\ell}$, which coincides step-by-step with the deterministic forward simulation $Y _ j = \alpha _ 1 Y _ {j-1} + \cdots + \alpha _ p Y _ {j-p}$ initialized at $Y _ 0 = 1$ and $Y _ {-1} = \cdots = Y _ {1-p} = 0$ (Method 1).

**Note.** Section 14.26 Impulse Response Function. Source passage: Ch_14/Ch_14.md, lines 1161-1199; manuscript p. 475-476.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Definition (14.27 ARMA and ARIMA processes)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.3 differences and growth rates), Definition (14.7 ergodicity)

**Statement.**
The **autoregressive-moving-average process**, denoted **ARMA(p,q)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+\theta _ {0} e _ {t}+\theta _ {1} e _ {t-1}+\theta _ {2} e _ {t-2}+\cdots+\theta _ {q} e _ {t-q} \qquad (14.43)
$$

where $e _ {t}$ is a strictly stationary and erogodic white noise process. It can be written using lag operator notation as $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+\theta(\mathrm{L}) e _ {t}$.

The process $Y _ {t}$ follows an **autoregressive-integrated moving-average process**, denoted **ARIMA(p,d,q)**, if $\Delta^{d} Y _ {t}$ is ARMA(p,q). It can be written using lag operator notation as $\alpha(\mathrm{L})(1-\mathrm{L})^{d} Y _ {t}=\alpha _ {0}+\theta(\mathrm{L}) e _ {t}$.

**Note (addendum).** Mathematical completion: Two structural points are essential for Lean 4 formalization of $\mathop{\mathrm{ARMA}}\nolimits(p, q)$ and $\mathop{\mathrm{ARIMA}}\nolimits(p, d, q)$ (Brockwell and Davis (1991, Definition 3.1.2) and Brockwell and Davis (1991, Section 9.1)): (1) In $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \theta(\mathrm{L})e _ t$, canonical minimal order $(p, q)$ requires $\alpha _ p \ne 0$, $\theta _ q \ne 0$, and *coprimality* $\gcd(\alpha(z), \theta(z)) = 1$ (no common complex roots; see `Result (14.29 non-identification of MA and ARMA models)`). Also distinguish *causality* ($\alpha(z) \ne 0$ for all $\vert z\vert \le 1$, so $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \psi(\mathrm{L})e _ t$ with $\psi(z) = \theta(z)/\alpha(z) = \sum _ {j=0}^\infty \psi _ j z^j$ depending only on past/current shocks) from *invertibility* ($\theta(z) \ne 0$ for all $\vert z\vert \le 1$, so $e _ t = -\frac{\alpha _ 0}{\theta(1)} + \pi(\mathrm{L})Y _ t$ with $\pi(z) = \alpha(z)/\theta(z)$ recovering $e _ t$ from past/current $Y _ s$, Brockwell and Davis (1991, Theorem 3.1.2)). (2) For $d \ge 1$, an $\mathop{\mathrm{ARIMA}}\nolimits(p, d, q)$ process $(Y _ t) _ {t \ge 1-d}$ has stationary $d$-th difference $W _ t := (1 - \mathrm{L})^d Y _ t$ following a causal stationary $\mathop{\mathrm{ARMA}}\nolimits(p, q)$, while the level $Y _ t$ itself is non-stationary ($I(d){}$) and requires specifying $d$ initial values $(Y _ {1-d}, \dots, Y _ 0)$ to uniquely determine $(Y _ t) _ {t \ge 1}$ from $(W _ t) _ {t \ge 1}$ (e.g., for $d = 1$, $Y _ t = Y _ 0 + \sum _ {s=1}^t W _ s$ has variance growing at rate $O(t)$ when $\Omega _ W \gt 0$).

**Note.** Section 14.27 ARMA and ARIMA Processes. Source passage: Ch_14/Ch_14.md, lines 1209-1215, 1225-1225; manuscript p. 476.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Theorem 14.25

**Depends on:** Definition 14.2, Definition 14.7, Definition (14.7 ergodicity), Definition (14.18 infinite-order autoregressive representation and polynomial roots), Definition (14.25 AR(p) process and companion matrix), Definition (14.27 ARMA and ARIMA processes)

**Regime.** ARMA(p,q) process (14.43) with strictly stationary and ergodic white noise e_t and all roots of alpha(z) outside the unit circle

**Delivers.** strict stationarity, ergodicity, and convergent MA(infty) representation Y_t = mu + b(L) e_t with b_j = O(j^p beta^j) and sum\_{j=0}^infty &#124;b_j&#124; < infty

**Statement.**
**Theorem 14.25** The ARMA(p,q) process (14.43) is strictly stationary and ergodic if all roots of $\alpha(z)$ lie outside the unit circle. In this case we can write

$$
    Y _ {t}=\mu+b(\mathrm{\nobreakspace L}) e _ {t}
$$

where $b _ {j}=O\left(j^{p} \beta^{j}\right)$ and $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\lt\infty$.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+\theta _ {0} e _ {t}+\theta _ {1} e _ {t-1}+\theta _ {2} e _ {t-2}+\cdots+\theta _ {q} e _ {t-q} \qquad (14.43)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.25): Assume $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\vert e _ t\vert \lt \infty$, and every complex root of $\alpha(z) = 1 - \alpha _ 1 z - \cdots - \alpha _ p z^p = 0$ lies strictly outside the unit circle ($\vert z\vert \gt 1$; Brockwell and Davis (1991, Theorem 3.1.1)). (1) *Existence, causal* $\mathop{\mathrm{MA}}\nolimits(\infty)$ *expansion, strict stationarity, and ergodicity*: Set $u _ t := \theta(\mathrm{L})e _ t = e _ t + \sum _ {\ell=1}^q \theta _ \ell e _ {t-\ell}$ ($\theta _ 0 := 1$). Because $u _ t$ is a continuous finite-lag function of $(e _ t, \dots, e _ {t-q})$, $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic by `Theorem 14.5`, with $𝔼\vert u _ t\vert \le \big(\sum _ {\ell=0}^q \vert\theta _ \ell\vert\big)𝔼\vert e _ 0\vert \lt \infty$. Since $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + u _ t$ is an $\mathop{\mathrm{AR}}\nolimits(p)$ equation driven by the strictly stationary, ergodic, integrable innovation sequence $(u _ t) _ {t \in ℤ}$ and all roots of $\alpha(z) = 0$ satisfy $\vert z\vert \gt 1$, applying `Theorem 14.23` and `Theorem 14.24` (parts (2)–(3) of its completion) to $(u _ t) _ {t \in ℤ}$ proves that there exists a $ℙ$-a.s. unique strictly stationary solution $(Y _ t) _ {t \in ℤ}$ of $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \theta(\mathrm{L})e _ t$, that $(Y _ t) _ {t \in ℤ}$ is ergodic, and that $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \sum _ {k=0}^\infty b _ k u _ {t-k}$ converges absolutely $ℙ$-a.s. and in $L^1$, where $b(z) = \alpha(z)^{-1} = \sum _ {k=0}^\infty b _ k z^k$ satisfies $\vert b _ k\vert \le C\bar{\rho}^k$ ($\bar{\rho} \in (0, 1)$, $\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$). Substituting $u _ {t-k} = \sum _ {\ell=0}^q \theta _ \ell e _ {t-k-\ell}$ and rearranging the finite/absolutely summable double sum on the full-measure event $\bigcap _ {t \in ℤ}\lbrace\sum _ {j=0}^\infty \vert e _ {t-j}\vert\bar{\rho}^j \lt \infty\rbrace$ yields the explicit causal $\mathop{\mathrm{MA}}\nolimits(\infty)$ representation $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \sum _ {j=0}^\infty \psi _ j e _ {t-j}$ where $\psi(z) := \frac{\theta(z)}{\alpha(z)} = \sum _ {j=0}^\infty \psi _ j z^j$ has exponentially decaying coefficients $\psi _ j = \sum _ {\ell=0}^{\min(j, q)} \theta _ \ell b _ {j-\ell}$ satisfying $\sum _ {j=0}^\infty \vert\psi _ j\vert \le \big(\sum _ {\ell=0}^q \vert\theta _ \ell\vert\big)\big(\sum _ {k=0}^\infty \vert b _ k\vert\big) \lt \infty$. (2) *Note on invertibility and Wold innovation*: No condition on the roots of $\theta(z)$ is needed for stationarity or ergodicity; if in addition all roots of $\theta(z) = 0$ satisfy $\vert z\vert \gt 1$ and $e _ t \sim \mathrm{WN}(0, \sigma^2)$, then by `Theorem 14.19` (or Brockwell and Davis (1991, Theorem 3.1.2)), $\pi(z) := \frac{\alpha(z)}{\theta(z)} = 1 + \sum _ {k=1}^\infty \pi _ k z^k$ has exponentially decaying coefficients and $e _ t = -\frac{\alpha _ 0}{\theta(1)} + \pi(\mathrm{L})Y _ t$ coincides with the Wold innovation $Y _ t - 𝒫 _ {t-1}[Y _ t]$.

**Note.** Section 14.27 ARMA and ARIMA Processes. Source passage: Ch_14/Ch_14.md, lines 1217-1223; manuscript p. 476.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ARMAStability.lean#L156-L170)

---

### Theorem 14.26

**Depends on:** Definition (14.12 strong mixing and beta-mixing), Definition (14.18 infinite-order autoregressive representation and polynomial roots), Definition (14.21 infinite-order moving average process), Definition (14.25 AR(p) process and companion matrix)

**Regime.** linear process Y_t = mu + sum\_{j=0}^infty theta_j e\_{t-j} with i.i.d. e_t satisfying E&#124;e_t&#124;^r < infty (r > 0) and L^1-Lipschitz density (14.44), roots of theta(z) outside the unit circle, sum\_{j=0}^infty &#124;theta_j&#124; < infty, and sum\_{k=1}^infty (sum\_{j=k}^infty &#124;theta_j&#124;)^{r/(1+r)} < infty

**Delivers.** explicit upper bound on alpha(ell) <= 4 beta(ell) and both beta-mixing (absolute regularity) and strong mixing of Y_t

**Statement.**
**Theorem 14.26** Suppose that $Y _ {t}=\mu+\sum _ {j=0}^{\infty} \theta _ {j} e _ {t-j}$ satisfies the following conditions:

1. $e _ {t}$ is i.i.d. with $𝔼\left\vert e _ {t}\right\vert^{r}\lt\infty$ for some $r\gt0$ and density $f(x)$ which satisfies

$$
    \int _ {-\infty}^{\infty}\vert f(x-u)-f(x)\vert d x \leq C\vert u\vert \qquad (14.44)
$$

for some $C\lt\infty$.

2. All roots of $\theta(z)=0$ lie outside the unit circle and $\sum _ {j=0}^{\infty}\left\vert\theta _ {j}\right\vert\lt\infty$.
3. $\sum _ {k=1}^{\infty}\left(\sum _ {j=k}^{\infty}\left\vert\theta _ {j}\right\vert\right)^{r /(1+r)}\lt\infty$.
Then for some $B\lt\infty$

$$
    \alpha(\ell) \leq 4 \beta(\ell) \leq B \sum _ {k=\ell}^{\infty}\left(\sum _ {j=k}^{\infty}\left\vert\theta _ {j}\right\vert\right)^{r /(1+r)}
$$

and $Y _ {t}$ is absolutely regular and strong mixing.

**Proof.** Not proved in source. Attributed in the text to Pham and Tran (1985).

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.26): This fundamental mixing bound for linear and $\mathop{\mathrm{ARMA}}\nolimits$ processes is due to Pham and Tran (1985, Theorem 2.1) (see also Gorodetskii (1977), Chanda (1974), and Davidson (1994, Theorem 14.9)). Three essential precision points are needed for Lean 4 formalization: (1) *Exponent regime* $r \ge 1$ *vs* $0 \lt r \lt 1$ *in `Theorem 14.26`(1)*: In Pham and Tran (1985, Theorem 2.1), the tail bound on the absolute regularity ($\beta$-mixing, hence $2\alpha(\ell) \le \beta(\ell){}$) coefficient of $Y _ t = \mu + \sum _ {j=0}^\infty \theta _ j e _ {t-j}$ under $\int _ {-\infty}^\infty \vert f(x) - f(x - u)\vert\thinspace dx \le C\vert u\vert$ (satisfied whenever $f \in W^{1,1}(ℝ)$ is absolutely continuous with $\int _ {-\infty}^\infty \vert f'(x)\vert\thinspace dx \lt \infty$, e.g., Gaussian, $\text{Student-}t$, logistic, Laplace, or Gamma densities with shape $k \gt 1$; for shape $k \lt 1$, (14.44) fails because $\int _ {-\infty}^{\infty}\vert f(x - u) - f(x)\vert\thinspace dx \ge \int _ {0}^{u} f(x)\thinspace dx \asymp u^{k}$ as $u \downarrow 0$) requires two conditions: (i) a non-cancellation / invertibility root condition $\sum _ {j=0}^\infty \theta _ j z^j \ne 0$ on $\vert z\vert \le 1$ when bounding Markovian state transitions (or for general linear processes, Gorodetskii (1977) / Davidson (1994, Theorem 14.9)), and (ii) moment decay depending on whether $r \ge 1$ or $0 \lt r \lt 1$. Specifically, for $r \ge 1$, Minkowski's inequality on $R _ {t,k} = \sum _ {j=k}^\infty \theta _ j e _ {t-j}$ gives $(𝔼\vert R _ {t,k}\vert^r)^{1/r} \le \Vert e _ 0\Vert _ r \sum _ {j=k}^\infty \vert\theta _ j\vert$, whereas for $0 \lt r \lt 1$, $\vert a + b\vert^r \le \vert a\vert^r + \vert b\vert^r$ is subadditive rather than convex ($(\sum \vert\theta _ j\vert)^r \le \sum \vert\theta _ j\vert^r$, the reverse inequality!), so for $0 \lt r \lt 1$ the summability condition in Pham and Tran (1985, Theorem 2.1) requires $\sum _ {k=1}^\infty \big(\sum _ {j=k}^\infty \vert\theta _ j\vert^r\big)^{\frac{1}{1+r}} \lt \infty$ (for $r \ge 1$, Pham and Tran (1985, Theorem 2.1) obtain $\beta(\ell) \le K \sum _ {m=\ell}^\infty \big(\sum _ {j=m}^\infty \vert\theta _ j\vert\big)^{\frac{r}{1+r}}$ under $\theta(z) \ne 0$ on $\vert z\vert \le 1$). (2) *Extension (ARMA case) of `Theorem 14.26` from Pham and Tran (1985, Theorem 2.1)*: For a causal $\mathop{\mathrm{ARMA}}\nolimits(p, q)$ process $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \theta(\mathrm{L})e _ t$ whose autoregressive roots satisfy $\vert z\vert \gt 1$ (`Theorem 14.25`), write $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \theta(\mathrm{L})X _ t$ where $X _ t$ is the causal $\mathop{\mathrm{AR}}\nolimits(p)$ process $\alpha(\mathrm{L})X _ t = e _ t$, with companion Markov state $\widetilde{X} _ t = (X _ t, \dots, X _ {t-p+1})' = 𝑨\widetilde{X} _ {t-1} + e _ 1 e _ t$. Under $\Vert 𝑨^k\Vert \le C _ 0 \bar{\rho}^k$ ($\bar{\rho} \in (0, 1)$, `Theorem 14.24`), for any initial states $x, x' \in ℝ^p$ at time ${0}$, unrolling $p$ steps shows $\widetilde{X} _ p = 𝑨^p x + \sum _ {j=0}^{p-1} 𝑨^j e _ 1 e _ {p-j}$ where $𝑴 _ p := [e _ 1, 𝑨e _ 1, \dots, 𝑨^{p-1}e _ 1] \in ℝ^{p \times p}$ is lower-triangular with ${1}$'s on the diagonal ($\det 𝑴 _ p = 1$, invertible!). Hence given $\widetilde{X} _ 0 = x$, $\widetilde{X} _ p$ has joint density $g _ p(w \mid x) = \prod _ {j=1}^p f\big([𝑴 _ p^{-1}(w - 𝑨^p x)] _ j\big)$. By telescoping product differences and $\int _ {ℝ} \vert f(u - \delta) - f(u)\vert\thinspace du \le L\vert\delta\vert$ ($L = \int \vert f'\vert$), total variation satisfies $\Vert P^\ell(x, \cdot) - P^\ell(x', \cdot)\Vert _ {\mathrm{TV}} \le \min(2, C _ 1 \Vert 𝑨^{\ell-p}(x - x')\Vert) \le 2\min(1, C _ 2 \bar{\rho}^\ell (\Vert x\Vert + \Vert x'\Vert))$ for $\ell \ge p$. Integrating against the stationary law of $(\widetilde{X} _ 0, \widetilde{X} _ 0')$ using $\min(1, u) \le u^{\min(r, 1)}$ and $𝔼\Vert\widetilde{X} _ 0\Vert^r \le C _ 3 𝔼\vert e _ 0\vert^r \lt \infty$ (via $\bar{\rho}^{jr}$ for $0 \lt r \lt 1$ or Minkowski for $r \ge 1$) yields exponential $\beta$-mixing $\beta _ {\widetilde{X}}(\ell) \le C _ 4 (\bar{\rho}^{\min(r, 1)/2})^\ell$! Finally, since $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + X _ t + \sum _ {j=1}^q \theta _ j X _ {t-j}$ is a finite $q$-lag measurable function of $X _ t$, `Theorem 14.12` yields $\alpha _ Y(\ell) \le \frac{1}{2}\beta _ X(\ell - q) \le C\lambda^\ell$ for $\lambda := \bar{\rho}^{\min(r, 1)/2} \in (0, 1)$ and all ${\ell \ge 1}$ (note that reducing through the companion $\mathop{\mathrm{AR}}\nolimits(p)$ state $X _ t$ and `Theorem 14.12` avoids needing any invertibility condition on $\theta(z)$ in this ARMA extension!).

**Note.** Section 14.28 Mixing Properties of Linear Processes. Source passage: Ch_14/Ch_14.md, lines 1235-1248; manuscript p. 477.

**Note (references).** (1) Chanda, K. C. (1974): “Strong mixing properties of linear stochastic processes,” *Journal of Applied Probability*, 11, 401-408. · [DOI 10.2307/3212764](https://doi.org/10.2307/3212764) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Gorodetskii, V. V. (1977): “On the strong mixing property for linear sequences,” *Theory of Probability and Its Applications*, 22, 411-413. · [DOI 10.1137/1122049](https://doi.org/10.1137/1122049) (4) Pham, Tuan D. and Lanh T. Tran (1985): “Some mixing properties of time series models,” *Stochastic Processes and their Applications*, 19, 297-303. · [DOI 10.1016/0304-4149(85)90031-6](https://doi.org/10.1016/0304-4149%2885%2990031-6)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/LinearFilterMixing.lean#L993-L1104)

---

### Definition (14.29 identification from autocorrelation function)

**Depends on:** Definition (14.4 autocorrelations)

**Statement.**
The parameters of a model are identified if the parameters are uniquely determined by the probability distribution of the observations. In the case of linear time series analysis we typically focus on the first two moments of the observations (means, variances, covariances). We therefore say that the coefficients of a stationary MA, AR, or ARMA model are **identified** if they are uniquely determined by the autocorrelation function. That is, given the autocorrelation function $\rho(k)$, are the coefficients unique?

**Note (addendum).** Mathematical completion: Formally, let $𝒫$ be a statistical model of non-degenerate covariance-stationary processes ($\gamma _ \vartheta(0) \gt 0$) indexed by a parameter $\vartheta \in \Theta$, inducing the autocorrelation map $\Phi : \Theta \to ℝ^{ℕ}$, $\Phi(\vartheta) := (\rho _ \vartheta(k)) _ {k \ge 1}$. A parameter functional $g(\vartheta)$ is *identified from the autocorrelation function* on $\Theta$ iff $\Phi(\vartheta _ 1) = \Phi(\vartheta _ 2) \implies g(\vartheta _ 1) = g(\vartheta _ 2)$ for all $\vartheta _ 1, \vartheta _ 2 \in \Theta$ (Brockwell and Davis (1991, Section 3.5)). Note that $(\rho(k)) _ {k \ge 1}$ is scale-invariant ($\widetilde{Y} _ t = c Y _ t$ for $c \gt 0$ has identical $\rho(k){}$), so identifying the innovation variance $\sigma^2$ and mean $\mu$ additionally requires the unconditional mean $𝔼[Y _ t] = \mu$ and variance $\gamma(0)$ (together $(\gamma(k)) _ {k \in ℤ}$ determines the entire second-order structure and, for zero-mean Gaussian processes, the entire finite-dimensional probability law!).

**Note.** Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1260-1260; manuscript p. 477.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

[Previous part](part_05.md) · [Next part](part_07.md)
