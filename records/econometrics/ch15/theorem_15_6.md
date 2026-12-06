[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.6

**Depends on:** Definition 15.1, Definition (15.6 first-order vector autoregression), Theorem 14.21, Theorem 14.6, hansen_2022_probabilitystatistics :: Theorem A.3

**Regime.** VAR(1) process Y_t = a_0 + A_1 Y\_{t-1} + e_t with strictly stationary and ergodic white noise e_t satisfying E&#124;&#124;e_t&#124;&#124; < infty and &#124;lambda_i(A_1)&#124; < 1 for i = 1, ..., m

**Delivers.** strict stationarity and ergodicity of the VAR(1) process Y_t

**Statement.**
**Theorem 15.6** If $e _ {t}$ is strictly stationary, ergodic, $𝔼\left\Vert e _ {t}\right\Vert\lt\infty$, and $\left\vert\lambda _ {i}\left(𝑨 _ {1}\right)\right\vert\lt1$ for $i=1, \ldots, m$, then the VAR(1) process $Y _ {t}$ is strictly stationary and ergodic.

**Referenced equations:**

$$
    𝑱 _ {i}=\left[\begin{array}{ccc}
    \lambda _ {i} & 1 & 0 \cr
    0 & \lambda _ {i} & 1 \cr
    0 & 0 & \lambda _ {i}
    \end{array}\right] \qquad (\text{A.7})
$$

**Proof.**
Without loss of generality assume $a _ {0}=0$.

By the Jordan matrix decomposition (see Section A.13), $𝑨=𝑷 𝑱 𝑷^{-1}$ where $𝑱=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝑱 _ {1}, \ldots, 𝑱 _ {r}\right\rbrace$ is in Jordan normal form. The dimension of each Jordan block $𝑱 _ {i}$ is determined by the multiplicity of the eigenvalues $\lambda _ {i}$ of $𝑨$. For unique eigenvalues $\lambda _ {i}, 𝑱 _ {i}=\lambda _ {i}$. For eigenvalues $\lambda _ {i}$ with double multiplicity the Jordan blocks take the form

$$
    𝑱 _ {i}=\left[\begin{array}{cc}
    \lambda _ {i} & 1 \cr
    0 & \lambda _ {i}
    \end{array}\right] .
$$

For eigenvalues with multiplicity $s\gt2$ the Jordan blocks are $s \times s$ upper diagonal with the eigenvalue on the diagonal and 1 immediately above the diagonal (see A.7).

Define $X _ {t}=𝑷^{-1} Y _ {t}$ and $u _ {t}=𝑷^{-1} e _ {t}$, which satisfy $X _ {t}=𝑱 X _ {t-1}+u _ {t}$. Partition $X _ {t}$ and $u _ {t}$ conformably with $𝑱$. The $i^{t h}$ set satisfy $X _ {i t}=𝑱 _ {i} X _ {i, t-1}+u _ {i t}$. We now show that $X _ {i t}$ is strictly stationary and ergodic, from which we deduce that $Y _ {t}=𝑷 X _ {t}$ is strictly stationary and ergodic.

For single dimension blocks $𝑱 _ {i}=\lambda _ {i}$, so $X _ {i t}=\lambda _ {i} X _ {i, t-1}+u _ {i t}$ which is an AR(1) model with coefficient $\lambda _ {i}$ and innovation $u _ {i t}$. The assumptions imply $\left\vert\lambda _ {i}\right\vert\lt1$ and $𝔼\left\vert u _ {i t}\right\vert\lt\infty$ so the conditions of Theorem 14.21 are satisfied, implying that $X _ {i t}$ is strictly stationary and ergodic.

For blocks with dimension two, by back-substitution we find $X _ {i t}=\sum _ {\ell=0}^{\infty} 𝑱 _ {i}^{\ell} u _ {i, t-\ell}$. By direct calculation we find that

$$
    𝑱 _ {i}^{\ell}=\left[\begin{array}{cc}
    \lambda _ {i}^{\ell} & \ell \lambda _ {i}^{\ell-1} \cr
    0 & \lambda _ {i}^{\ell}
    \end{array}\right] .
$$

Partitioning $X _ {i t}=\left(X _ {1 i t}, X _ {2 i t}\right)$ and $u _ {i t}=\left(u _ {1 i t}, u _ {2 i t}\right)$ this means that

$$
    \begin{aligned}
    & X _ {1 i t}=\sum _ {\ell=0}^{\infty} \lambda _ {i}^{\ell} u _ {1 i, t-\ell}+\sum _ {\ell=0}^{\infty} \ell \lambda _ {i}^{\ell} u _ {2 i, t-\ell} \cr
    & X _ {2 i t}=\sum _ {\ell=0}^{\infty} \lambda _ {i}^{\ell} u _ {2 i, t-\ell} .
    \end{aligned}
$$

The series $\sum _ {\ell=0}^{\infty} \lambda _ {i}^{\ell}$ and $\sum _ {\ell=0}^{\infty} \ell \lambda _ {i}^{\ell}$ are convergent by the ratio test (Theorem A.3 of *Probability and Statistics for Economists*) because $\left\vert\lambda _ {i}\right\vert\lt1$. Thus the above sums satisfy the conditions of Theorem 14.6 so are strictly stationary and ergodic as required.

Blocks with multiplicity $s\gt2$ are handled by similar but more tedious calculations.

**Note (printed slip).** In the proof's analysis of two-dimensional Jordan blocks, the expansion of $X _ {1i t}$ and the ratio-test series print $\ell \lambda _ i^{\ell}$; read $\ell \lambda _ i^{\ell - 1}$ to match the $(1, 2)$ entry of $𝑱 _ i^{\ell}$.

**Note (addendum).** Mathematical completion: Four mathematical gaps in the printed proof are completed as follows. (1) *Nonzero intercept* $a _ 0 \ne 0$: Because $\vert\lambda _ i(𝑨 _ 1)\vert \lt 1$ for all $i = 1, \dots, m$, ${1}$ is not an eigenvalue of $𝑨 _ 1$, so $\det(𝑰 _ m - 𝑨 _ 1) = \prod _ {i=1}^m (1 - \lambda _ i(𝑨 _ 1)) \ne 0$ and $\mu := (𝑰 _ m - 𝑨 _ 1)^{-1}a _ 0 \in ℝ^m$ exists uniquely; setting $\widetilde{Y} _ t := Y _ t - \mu$ reduces $Y _ t = a _ 0 + 𝑨 _ 1 Y _ {t-1} + e _ t$ to $\widetilde{Y} _ t = 𝑨 _ 1 \widetilde{Y} _ {t-1} + e _ t$, and adding the constant $\mu$ preserves strict stationarity and ergodicity (`Theorem 14.5`). (2) *Complex Jordan blocks of arbitrary size* $s \ge 1$: By `Result (A.13 Jordan matrix decomposition)` (Horn and Johnson (2012, Theorem 3.1.11)), over $ℂ^{m \times m}$ there exists invertible $𝑷 \in ℂ^{m \times m}$ such that $𝑨 _ 1 = 𝑷\mathop{\mathrm{diag}}\nolimits(𝑱 _ 1, \dots, 𝑱 _ r)𝑷^{-1}$, where each $s _ i \times s _ i$ Jordan block writes as $𝑱 _ i = \lambda _ i 𝑰 _ {s _ i} + 𝑵 _ i$ with $\vert\lambda _ i\vert \lt 1$ and superdiagonal shift $𝑵 _ i$ satisfying $𝑵 _ i^{s _ i} = 𝟎$ and $(\lambda _ i 𝑰 _ {s _ i})𝑵 _ i = 𝑵 _ i(\lambda _ i 𝑰 _ {s _ i})$. By the binomial theorem, for every ${\ell \ge 0}$, $𝑱 _ i^{\ell} = \sum _ {q=0}^{\min(\ell, s _ i - 1)} \binom{\ell}{q}\lambda _ i^{\ell - q}𝑵 _ i^q$ (confirming $\ell \lambda _ i^{\ell - 1}$ for $s _ i = 2$). Choosing $\rho \in (\max _ {1 \le i \le r}\vert\lambda _ i\vert, 1)$, since $\binom{\ell}{q}\vert\lambda _ i\vert^{\ell - q}\rho^{-\ell} \to 0$ as $\ell \to \infty$ for each $0 \le q \lt s _ i$ (if $\lambda _ i = 0$, $𝑱 _ i^{\ell} = 𝟎$ for $\ell \ge s _ i$), there exists $C _ i \lt \infty$ with $\Vert 𝑱 _ i^{\ell}\Vert _ 2 \le C _ i \rho^{\ell}$ for all ${\ell \ge 0}$, hence $\Vert 𝑨 _ 1^{\ell}\Vert _ 2 \le \Vert 𝑷\Vert _ 2\Vert 𝑷^{-1}\Vert _ 2(\max _ i C _ i)\rho^{\ell}$ (also implied directly by Gelfand's spectral radius formula $\lim _ {\ell \to \infty} \Vert 𝑨 _ 1^{\ell}\Vert^{1/\ell} = \rho(𝑨 _ 1) \lt 1$ in Horn and Johnson (2012, Corollary 5.6.14)), so $\sum _ {\ell=0}^{\infty} \Vert 𝑨 _ 1^{\ell}\Vert _ 2 \le C/(1 - \rho) \lt \infty$. (3) *Joint strict stationarity and ergodicity*: Note that proving marginal strict stationarity and ergodicity of each block $X _ {i t}$ separately does not by itself imply *joint* strict stationarity and ergodicity of $X _ t = (X _ {1t}^{\prime}, \dots, X _ {rt}^{\prime})^{\prime}$; instead, applying `Theorem 15.4` directly to the real series $Y _ t^\ast := \mu + \sum _ {\ell=0}^{\infty} 𝑨 _ 1^{\ell}e _ {t-\ell}$ (which converges $ℙ$-a.s. and in $L^1$ since $𝔼\Vert e _ t\Vert \lt \infty$ and $\sum _ {\ell=0}^{\infty} \Vert 𝑨 _ 1^{\ell}\Vert _ 2 \lt \infty$) immediately establishes that $(Y _ t^\ast) _ {t \in ℤ}$ is jointly strictly stationary and ergodic and satisfies $Y _ t^\ast = a _ 0 + 𝑨 _ 1 Y _ {t-1}^\ast + e _ t$ $ℙ$-a.s. (4) *Stationary uniqueness*: If $(Y _ t) _ {t \in ℤ}$ is any process satisfying $Y _ t = a _ 0 + 𝑨 _ 1 Y _ {t-1} + e _ t$ with $\sup _ {t \in ℤ} 𝔼\Vert Y _ t\Vert = M \lt \infty$ (or any stationary process via $𝑨 _ 1^K Y _ {t-K} \xrightarrow{p} 0$), iterating $K$ steps gives $Y _ t - Y _ t^\ast = 𝑨 _ 1^K(Y _ {t-K} - Y _ {t-K}^\ast)$, whose $L^1$ norm is at most $\Vert 𝑨 _ 1^K\Vert _ 2(M + 𝔼\Vert Y _ 0^\ast\Vert) \to 0$ as $K \to \infty$, so $Y _ t = Y _ t^\ast$ $ℙ$-a.s. for all $t \in ℤ$ (whereas at $\vert\lambda _ 1(𝑨 _ 1)\vert = 1$ with ${\Sigma \gt 0}$, e.g. $Y _ t = Y _ {t-1} + e _ t$ with $e _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 𝑰 _ m)$, no stationary solution exists).

**Note.** Section 15.6 VAR(1) Model. Source passage: Ch_15/Ch_15.md, lines 234-234; proof lines 1213-1250; manuscript p. 517.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARStability.lean#L114-L172)
