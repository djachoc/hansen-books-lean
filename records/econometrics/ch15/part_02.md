[Econometrics: records](../README.md) / [`ch15`](../ch15.md) / part 2 of 4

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

---

### Definition (15.7 p-th order vector autoregression and characteristic roots)

**Depends on:** Definition (15.2 vector autoregressive model), Definition 15.1

**Statement.**
The **p**$^{t h}$**-order vector autoregressive process**, denoted **VAR(p)**, is

$$
    Y _ {t}=a _ {0}+𝑨 _ {1} Y _ {t-1}+\cdots+𝑨 _ {p} Y _ {t-p}+e _ {t}
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process.

We can write the model using the lag operator notation as

$$
    𝑨(\mathrm{L}) Y _ {t}=a _ {0}+e _ {t}
$$

where

$$
    𝑨(z)=𝑰 _ {m}-𝑨 _ {1} z-\cdots-𝑨 _ {p} z^{p} .
$$

The condition for stationarity of the system can be expressed as a restriction on the roots of the determinantal equation of the autoregressive polynomial. Recall, a **root** $r$ of $\mathop{\mathrm{det}}\nolimits(𝑨(z))$ is a solution to $\mathop{\mathrm{det}}\nolimits(𝑨(r))=0$.

**Note (addendum).** Mathematical completion: Here $\det 𝑨(z) = \det(𝑰 _ m - 𝑨 _ 1 z - \dots - 𝑨 _ p z^p)$ is a scalar polynomial in $z \in ℂ$ of degree $d \le mp$ with constant term $\det 𝑨(0) = \det(𝑰 _ m) = 1$ (so $z = 0$ is never a root, and $d \lt mp$ occurs whenever $\det 𝑨 _ p = 0$, e.g., when some equations have shorter lag length). Regarding dynamic cross-variable links (`Definition (14.44 Granger causality)`), partition $Y _ t = (Y _ {1t}^{\prime}, Y _ {2t}^{\prime})^{\prime}$ into blocks of sizes $m _ 1 + m _ 2 = m$: in a stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ with nonsingular innovation covariance ${\Sigma \gt 0}$, $Y _ {2t}$ fails to Granger-cause $Y _ {1t}$ one step ahead in linear MSE if and only if the upper-right lag blocks satisfy $𝑨 _ {12,\ell} = 𝟎 _ {m _ 1 \times m _ 2}$ for all $\ell = 1, \dots, p$ (Lütkepohl (2005, Corollary 2.2.1)), which in this two-block partition is also equivalent to $h$-step non-causality for all $h \ge 1$ and to $\Theta _ {12,h} = 𝟎$ for all $h \ge 1$ (Lütkepohl (2005, Proposition 2.2)). By contrast, when $Y _ t = (Y _ {1t}^{\prime}, Y _ {2t}^{\prime}, Y _ {3t}^{\prime})^{\prime}$ has three or more blocks ($m \ge 3$), ${1}$-step non-causality $𝑨 _ {12,\ell} = 𝟎$ ($\ell = 1, \dots, p$) does *not* prevent $Y _ {2t}$ from Granger-causing $Y _ {1t}$ at horizon $h \ge 2$ via indirect channels $Y _ {2,t-1} \to Y _ {3t} \to Y _ {1,t+1}$ ($𝑨 _ {13,1}𝑨 _ {32,1} \ne 𝟎$), as proved in Dufour and Renault (1998, Proposition 4.2).

**Note.** Section 15.7 VAR(p) Model. Source passage: Ch_15/Ch_15.md, lines 240-260; manuscript p. 517.

**Note (references).** (1) Dufour, Jean-Marie and Eric Renault (1998): “Short run and long run causality in time series: Theory,” *Econometrica*, 66, 1099-1125. · [DOI 10.2307/2999631](https://doi.org/10.2307/2999631) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Theorem 15.7

**Depends on:** Definition 15.1, Definition (15.7 p-th order vector autoregression and characteristic roots), Theorem 14.23

**Regime.** VAR(p) process with strictly stationary and ergodic white noise e_t (finite second moment from Definition 15.1) and all roots r of det(A(z)) = 0 satisfying &#124;r&#124; > 1

**Delivers.** strict stationarity and ergodicity of the VAR(p) process Y_t

**Statement.**
**Theorem 15.7** If all roots $r$ of $\mathop{\mathrm{det}}\nolimits(𝑨(z))$ satisfy $\vert r\vert\gt1$ then the VAR(p) process $Y _ {t}$ is strictly stationary and ergodic.

**Proof.** Not proved in source. The book says: "The proof is structurally identical to that of Theorem 14.23 so is omitted."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.7): Assume $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic in $ℝ^m$ with $𝔼\Vert e _ t\Vert \lt \infty$ (implied by $\Sigma = 𝔼[e _ t e _ t^{\prime}] \lt \infty$ in `Definition 15.1` via Cauchy-Schwarz $𝔼\Vert e _ t\Vert \le (\mathop{\mathrm{tr}}\nolimits\Sigma)^{1/2} \lt \infty$). *Proof* (cf. Lütkepohl (2005, Proposition 2.1)): Define the $mp \times 1$ companion state $\widetilde{Y} _ t := (Y _ t^{\prime}, Y _ {t-1}^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime}$, intercept $\widetilde{a} _ 0 := (a _ 0^{\prime}, 0, \dots, 0)^{\prime} \in ℝ^{mp}$, innovation $\widetilde{e} _ t := (e _ t^{\prime}, 0, \dots, 0)^{\prime} \in ℝ^{mp}$, selector $𝑱 := [𝑰 _ m, 𝟎 _ {m \times m(p-1)}] \in ℝ^{m \times mp}$, and $mp \times mp$ companion matrix $𝑭$ whose first $m$ rows are $[𝑨 _ 1, 𝑨 _ 2, \dots, 𝑨 _ p]$ and whose remaining $m(p - 1)$ rows are $[𝑰 _ {m(p-1)}, 𝟎 _ {m(p-1) \times m}]$. Then $Y _ t = a _ 0 + \sum _ {\ell=1}^p 𝑨 _ {\ell}Y _ {t-\ell} + e _ t$ for all $t \in ℤ$ if and only if $\widetilde{Y} _ t = \widetilde{a} _ 0 + 𝑭\widetilde{Y} _ {t-1} + \widetilde{e} _ t$ for all $t \in ℤ$ with $Y _ t = 𝑱\widetilde{Y} _ t$. To relate the eigenvalues of $𝑭$ to the roots of $\det 𝑨(z) = 0$, fix any $z \in ℂ$ and define the $mp \times mp$ unit lower block-triangular matrix $𝑳(z)$ partitioned into $p \times p$ blocks of size $m \times m$ with $(j, k)$-block $𝑳 _ {j k}(z) = z^{j-k}𝑰 _ m$ for $1 \le k \le j \le p$ and $𝟎$ for $j \lt k$, so $\det 𝑳(z) = 1$. Multiplying $(𝑰 _ {m p} - 𝑭z)𝑳(z)$ blockwise gives $(1, 1)$-block $𝑰 _ m - \sum _ {\ell=1}^p 𝑨 _ {\ell}z^{\ell} = 𝑨(z)$, $(1, k)$-block $-\sum _ {\ell=k}^p 𝑨 _ {\ell}z^{\ell-k+1}$ ($2 \le k \le p$), and for row $j \ge 2$ gives $-z𝑰 _ m 𝑳 _ {j-1,k}(z) + 𝑳 _ {j k}(z) = 𝟎$ when $k \lt j$, $𝑰 _ m$ when $k = j$, and $𝟎$ when $k \gt j$. Thus $(𝑰 _ {m p} - 𝑭z)𝑳(z)$ is block upper-triangular with diagonal blocks $(𝑨(z), 𝑰 _ m, \dots, 𝑰 _ m)$, proving the exact determinantal identity $\det(𝑰 _ {mp} - 𝑭z) = \det 𝑨(z)$ for all $z \in ℂ$. Consequently, for any $\lambda \in ℂ \setminus \lbrace0\rbrace$, $\det(\lambda 𝑰 _ {mp} - 𝑭) = \lambda^{mp}\det(𝑰 _ {mp} - 𝑭\lambda^{-1}) = \lambda^{mp}\det 𝑨(\lambda^{-1})$, so ${\lambda \ne 0}$ is an eigenvalue of $𝑭$ if and only if $r = \lambda^{-1}$ is a root of $\det 𝑨(z) = 0$ (while $\lambda = 0$ automatically satisfies ${\vert\lambda\vert \lt 1}$). Hence $\vert r\vert \gt 1$ for all roots of $\det 𝑨(z) = 0$ is equivalent to $\vert\lambda _ i(𝑭)\vert \lt 1$ for all $i = 1, \dots, mp$. Because $\widetilde{e} _ t = 𝑱^{\prime}e _ t$ is a linear transformation of $e _ t$, $(\widetilde{e} _ t) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`) with $𝔼\Vert\widetilde{e} _ t\Vert _ 2 = 𝔼\Vert e _ t\Vert _ 2 \lt \infty$. Applying `Theorem 15.6` to the $\mathop{\mathrm{VAR}}\nolimits(1)$ $\widetilde{Y} _ t = \widetilde{a} _ 0 + 𝑭\widetilde{Y} _ {t-1} + \widetilde{e} _ t$ yields the unique stationary $L^1$ solution $\widetilde{Y} _ t = (𝑰 _ {mp} - 𝑭)^{-1}\widetilde{a} _ 0 + \sum _ {j=0}^{\infty} 𝑭^j \widetilde{e} _ {t-j}$, which is strictly stationary and ergodic; projecting via $Y _ t = 𝑱\widetilde{Y} _ t$ (`Theorem 14.5`) shows that $Y _ t = 𝑨(1)^{-1}a _ 0 + \sum _ {j=0}^{\infty} \Theta _ j e _ {t-j}$ with $\Theta _ j = 𝑱𝑭^j𝑱^{\prime}$ satisfying $\Vert\Theta _ j\Vert _ 2 \le \Vert 𝑭^j\Vert _ 2 \le C\rho^j$ ($\rho \in (\rho(𝑭), 1){}$), converging $ℙ$-a.s. and in $L^2(\Omega; ℝ^m)$ when $\Sigma \lt \infty$, is strictly stationary and ergodic.

**Note.** Section 15.7 VAR(p) Model. Source passage: Ch_15/Ch_15.md, lines 262-262; manuscript p. 517.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARCompanionStability.lean#L152-L218)

---

### Definition (15.8 VAR multivariate regression notation)

**Depends on:** Definition (15.2 vector autoregressive model)

**Statement.**
Define the $(m p+1) \times 1$ vector

$$
    X _ {t}=\left(\begin{array}{c}
    1 \cr
    Y _ {t-1} \cr
    Y _ {t-2} \cr
    \vdots \cr
    Y _ {t-p}
    \end{array}\right)
$$

and the $m \times(m p+1)$ matrix $𝑨^{\prime}=\left(a _ {0} \quad 𝑨 _ {1} \quad 𝑨 _ {2} \quad \cdots \quad 𝑨 _ {p}\right)$. Then the VAR system of equations can be written as

$$
    Y _ {t}=𝑨^{\prime} X _ {t}+e _ {t} . \qquad (15.5)
$$

This is a multivariate regression model. The error has covariance matrix

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

We can also write the coefficient matrix as $𝑨=\left(a _ {1} \quad a _ {2} \quad \cdots \quad a _ {m}\right)$ where $a _ {j}$ is the vector of coefficients for the $j^{t h}$ equation. Thus $Y _ {j t}=a _ {j}^{\prime} X _ {t}+e _ {j t}$.

In general, if $Y _ {t}$ is strictly stationary we can define the coefficient matrix $𝑨$ by linear projection.

$$
    𝑨=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}^{\prime}\right] .
$$

This holds whether or not $Y _ {t}$ is actually a VAR(p) process. By the properties of projection errors

$$
    𝔼\left[X _ {t} e _ {t}^{\prime}\right]=0 . \qquad (15.7)
$$

The projection coefficient matrix $𝑨$ is identified if $𝔼\left[X _ {t} X _ {t}^{\prime}\right]$ is invertible.

**Note (addendum).** Mathematical completion: Defining the linear projection matrix $𝑨 = (𝔼[X _ t X _ t^{\prime}])^{-1}𝔼[X _ t Y _ t^{\prime}]$ on a strictly stationary sequence $(Y _ t) _ {t \in ℤ}$ additionally requires finite second moments $𝔼\Vert Y _ t\Vert^2 \lt \infty$ (strict stationarity alone does not imply $𝔼\Vert X _ t X _ t^{\prime}\Vert \lt \infty$) and strict positive definiteness $𝑸 := 𝔼[X _ t X _ t^{\prime}] \gt 0$ (`Theorem 15.8`). Because each equation $j \in \lbrace1, \dots, m\rbrace$ shares the identical $(mp + 1) \times 1$ regressor vector $X _ t$, stacking $Y _ t = \bar{𝑿} _ t a + e _ t$ with $\bar{𝑿} _ t := 𝑰 _ m \otimes X _ t^{\prime}$ and $a := \mathop{\mathrm{vec}}\nolimits(𝑨)$ places (15.5) in the common-regressor systems framework of Chapter 11, and under covariance stationarity the centered slope blocks $[𝑨 _ 1, \dots, 𝑨 _ p]$ solve the multivariate Yule-Walker equations $\sum _ {\ell=1}^p 𝑨 _ {\ell}\boldsymbol{\Gamma} _ {k-\ell}^{\prime} = \boldsymbol{\Gamma} _ k$ ($k = 1, \dots, p$, where $\boldsymbol{\Gamma} _ h = \mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-h}){}$) with $a _ 0 = (𝑰 _ m - \sum _ {\ell=1}^p 𝑨 _ {\ell})𝔼[Y _ t]$ (Lütkepohl (2005, Section 2.1.4)).

**Note.** Section 15.8 Regression Notation. Source passage: Ch_15/Ch_15.md, lines 268-306; manuscript p. 518.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Theorem 15.8

**Depends on:** Definition (15.8 VAR multivariate regression notation), Theorem 14.28

**Regime.** strictly stationary m-vector time series Y_t with positive definite finite projection error covariance 0 < Sigma < infty

**Delivers.** positive definiteness of Q = E[X_t X_t'] and identification of the VAR projection coefficient matrix A

**Statement.**
**Theorem 15.8** If $Y _ {t}$ is strictly stationary and ${0\lt\Sigma\lt\infty}$ for $\Sigma$ defined in (15.6), then $𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$ and the coefficient vector (14.46) is identified.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
The assumption that ${\Sigma\gt0}$ means that if we regress $Y _ {1 t}$ on $Y _ {2 t}, \ldots, Y _ {p t}$ and $Y _ {t-1}, \ldots, Y _ {t-p}$ that the error will have positive variance. If $𝑸$ is singular then there is some $\gamma$ such that $\gamma^{\prime} 𝑸 \gamma=0$. As in the proof of Theorem 14.28 this means that the regression of $Y _ {1 t}$ on $Y _ {2 t}, \ldots, Y _ {p t}, Y _ {t-1}, \ldots, Y _ {t-p+1}$ has a zero variance. This is a contradiction. We conclude that $𝑸$ is not singular.

**Note (printed slip).** The statement prints "the coefficient vector (14.46) is identified"; read "the coefficient matrix $𝑨$ is identified" ((14.46) is the univariate AR($p$) projection vector from Chapter 14).

**Note (printed slip).** The proof prints $Y _ {2t}, \ldots, Y _ {pt}$ twice; read $Y _ {2t}, \ldots, Y _ {mt}$ since $Y _ t$ has dimension $m$ whereas $p$ is the lag length.

**Note (addendum).** The proof asserts that $\gamma^{\prime} 𝑸 \gamma = 0$ for a nonzero $\gamma$ implies that the regression of $Y _ {1t}$ on $Y _ {2t}, \ldots, Y _ {mt}, Y _ {t-1}, \ldots, Y _ {t-p+1}$ has zero error variance. A nonzero $\gamma$ in the nullspace of $𝑸$ may assign zero weight to the first coordinate in its earliest nonzero lag block, in which case the exact linear dependence holds for another component $Y _ {j t}$ rather than $Y _ {1t}$ (contradicting ${\Sigma \gt 0}$ via that component instead).

**Note (addendum).** Mathematical completion (valid proof of Theorem 15.8): First, assume explicitly that $𝔼\Vert Y _ t\Vert^2 \lt \infty$ so that $𝑸 = 𝔼[X _ t X _ t^{\prime}] \in ℝ^{(mp+1) \times (mp+1)}$ and $𝔼[X _ t Y _ t^{\prime}] \in ℝ^{(mp+1) \times m}$ are finite: strict stationarity with ${0 \lt \Sigma \lt \infty}$ alone does not guarantee $𝔼\Vert Y _ t\Vert^2 \lt \infty$ if $𝑨$ is fixed prior to defining $𝑸$ (for $m = p = 1$, $Y _ t = Z + \eta _ t$ with time-invariant Cauchy $Z$ independent of i.i.d. $\eta _ t \sim \mathrm{N}(0, 1)$ is strictly stationary and $Y _ t - Y _ {t-1} = \eta _ t - \eta _ {t-1}$ has variance ${2}$, yet $𝔼[Y _ t^2] = \infty$), whereas defining $e _ t = Y _ t - 𝒫[Y _ t \mid X _ t]$ via $L^2$ projection already presupposes $𝔼\Vert Y _ t\Vert^2 \lt \infty$. Second, to fix the coordinate-selection gap noted in the preceding addendum with a complete coordinate-free proof: since $𝑸 = 𝔼[X _ t X _ t^{\prime}] \ge 0$, suppose for contradiction that $\gamma^{\prime}𝑸\gamma = 𝔼[(\gamma^{\prime}X _ t)^2] = 0$ for some $\gamma = (\gamma _ 0, \gamma _ 1^{\prime}, \dots, \gamma _ p^{\prime})^{\prime} \in ℝ^{mp+1} \setminus \lbrace0\rbrace$ ($\gamma _ 0 \in ℝ$, $\gamma _ {\ell} \in ℝ^m$). Then $\gamma^{\prime}X _ t = \gamma _ 0 + \sum _ {\ell=1}^p \gamma _ {\ell}^{\prime}Y _ {t-\ell} = 0$ $ℙ$-a.s. If $\gamma _ 1 = \dots = \gamma _ p = 0$, then $\gamma _ 0^2 = 0$, contradicting ${\gamma \ne 0}$. Otherwise let $k := \min\lbrace\ell \in \lbrace1, \dots, p\rbrace : \gamma _ {\ell} \ne 0\rbrace$, so $\gamma _ k \in ℝ^m \setminus \lbrace0\rbrace$ and $\gamma _ 0 + \gamma _ k^{\prime}Y _ {t-k} + \sum _ {\ell=k+1}^p \gamma _ {\ell}^{\prime}Y _ {t-\ell} = 0$ $ℙ$-a.s. By strict stationarity (or covariance stationarity) of $(Y _ s) _ {s \in ℤ}$, shifting time forward by $k$ periods preserves the zero second moment, yielding $\gamma _ 0 + \gamma _ k^{\prime}Y _ t + \sum _ {\ell=k+1}^p \gamma _ {\ell}^{\prime}Y _ {t+k-\ell} = 0$ $ℙ$-a.s. Because $1 \le \ell - k \le p - 1$ for every $\ell \in \lbrace k + 1, \dots, p\rbrace$, the random variable $W _ t := -\gamma _ 0 - \sum _ {\ell=k+1}^p \gamma _ {\ell}^{\prime}Y _ {t-(\ell-k)} = c^{\prime}X _ t$ is an exact linear combination of the components of $X _ t = (1, Y _ {t-1}^{\prime}, \dots, Y _ {t-p}^{\prime})^{\prime}$ satisfying $\gamma _ k^{\prime}Y _ t = c^{\prime}X _ t$ $ℙ$-a.s. By optimality of the $L^2$ projection $𝒫[Y _ t \mid X _ t]$ ($e _ t = Y _ t - 𝒫[Y _ t \mid X _ t] \perp X _ t$), $0 \le \gamma _ k^{\prime}\Sigma\gamma _ k = 𝔼[(\gamma _ k^{\prime}e _ t)^2] = \min _ {b \in ℝ^{mp+1}} 𝔼[(\gamma _ k^{\prime}Y _ t - b^{\prime}X _ t)^2] \le 𝔼[(\gamma _ k^{\prime}Y _ t - c^{\prime}X _ t)^2] = 0$, contradicting ${\Sigma \gt 0}$ and $\gamma _ k \ne 0$. Thus $𝑸 \gt 0$, $𝑸^{-1}$ exists, and $𝑨 = 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}]$ is uniquely identified.

**Note.** Section 15.8 Regression Notation. Source passage: Ch_15/Ch_15.md, lines 308-308; proof lines 1252-1252; manuscript p. 518.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L286-L326). Also: [`PositiveVectorInnovations_window`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L184-L194), [`PositiveVectorInnovations_window_of_full`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L196-L202), [`theorem_15_8_window_nonzero_combination`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L204-L284), [`theorem_15_8`](../../../lean/Hansen_METRICS/Ch15/VARIdentification.lean#L143-L182)

---

### Definition (15.9 VAR least squares estimator)

**Depends on:** Definition (15.8 VAR multivariate regression notation)

**Statement.**
From Chapter 11 the systems estimator of a multivariate regression is least squares. The estimator can be written as

$$
    \widehat{𝑨}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {t}^{\prime}\right) .
$$

Alternatively, the coefficient estimator for the $j^{t h}$ equation is

$$
    \widehat{a} _ {j}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {j t}\right) .
$$

The least squares residual vector is $\widehat{e} _ {t}=Y _ {t}-\widehat{𝑨}^{\prime} X _ {t}$. The estimator of the covariance matrix is

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Referenced equations:**

$$
    Y _ {t}=𝑨^{\prime} X _ {t}+e _ {t} . \qquad (15.5)
$$

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

**Note (addendum).** Mathematical completion: Computing $\widehat{𝑨}$ over $t = 1, \dots, n$ requires observing $p$ pre-sample initial vectors $(Y _ {1-p}, \dots, Y _ 0)$ together with $(Y _ 1, \dots, Y _ n)$ ($n + p$ total time periods) and requires nonsingularity of $𝑿^{\prime}𝑿 = \sum _ {t=1}^n X _ t X _ t^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = mp + 1$, necessitating $n \ge mp + 1$). The residual covariance $\widehat{\Sigma} = \frac{1}{n}\widehat{𝑬}^{\prime}\widehat{𝑬}$ ($\widehat{𝑬} = (𝑰 _ n - 𝑷 _ {𝑿})𝒀$) is always symmetric positive semidefinite ($\widehat{\Sigma} \ge 0$), and strictly positive definite ($\widehat{\Sigma} \gt 0$, required for $\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}$ in AIC and $\mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ in OIRFs) iff $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑬}) = m$, which requires $n - (mp + 1) \ge m$, i.e., $n \ge m(p + 1) + 1$. Because every equation shares the identical design matrix $𝑿$, equation-by-equation OLS coincides identically in every finite sample with systems GLS / SUR for *any* positive definite ${\Sigma \gt 0}$ and with the conditional Gaussian MLE: $(\Sigma^{-1} \otimes 𝑿^{\prime}𝑿)^{-1}(\Sigma^{-1} \otimes 𝑿^{\prime})\mathop{\mathrm{vec}}\nolimits(𝒀) = (𝑰 _ m \otimes (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime})\mathop{\mathrm{vec}}\nolimits(𝒀) = \mathop{\mathrm{vec}}\nolimits(\widehat{𝑨})$ by Kronecker mixed-product inversion (`Theorem A.7`, Zyskind (1967, Theorem 1), Lütkepohl (2005, Proposition 3.4)). Unlike classical strictly exogenous regression, however, lagged dependent regressors violate $𝔼[e _ t \mid 𝑿] = 0$, inducing a nonzero finite-sample bias $𝔼[\widehat{𝑨}] - 𝑨 = O(n^{-1})$ (Pope (1990, Theorem 2) for a $\mathop{\mathrm{VAR}}\nolimits(1)$ with operator norm $\Vert 𝑨 _ 1\Vert \lt 1$).

**Note.** VAR models can be estimated in Stata using the `var` command; degrees-of-freedom adjustments to $\widehat{\Sigma}$ may be used, though there is no established finite-sample justification. Section 15.9 Estimation. Source passage: Ch_15/Ch_15.md, lines 314-330; manuscript p. 518-519.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (2) Pope, A. L. (1990). "Biases of estimators in multivariate non-Gaussian autoregressions." Journal of Time Series Analysis 11(3), 249–258. · [DOI 10.1111/j.1467-9892.1990.tb00056.x](https://doi.org/10.1111/j.1467-9892.1990.tb00056.x) (3) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)

---

### Theorem 15.9

**Depends on:** Definition (15.8 VAR multivariate regression notation), Theorem 15.8, Definition (15.9 VAR least squares estimator), Theorem 14.9

**Regime.** strictly stationary and ergodic m-vector time series Y_t with 0 < Sigma < infty

**Delivers.** consistency of the least squares coefficient estimator A_hat ->\_p A and residual covariance estimator Sigma_hat ->\_p Sigma as n -> infty

**Statement.**
**Theorem 15.9** If $Y _ {t}$ is strictly stationary, ergodic, and ${0\lt\Sigma\lt\infty}$ then $\widehat{𝑨} \xrightarrow[p]{ } 𝑨$ and $\widehat{\Sigma} \underset{p}{\longrightarrow} \Sigma$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Proof.**
If $Y _ {t}$ is strictly stationary and ergodic with finite variances then we can apply the Ergodic Theorem (Theorem 14.9) to deduce that

$$
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t} Y _ {t}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} Y _ {t}^{\prime}\right]
$$

and

$$
    \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} X _ {t}^{\prime}\right] .
$$

Since the latter is positive definite by Theorem 15.8 we conclude that $\widehat{𝑨}$ is consistent for $𝑨$. Standard manipulations show that $\widehat{\Sigma}$ is consistent as well.

**Note (printed slip).** In the consistency argument preceding the statement, the second display prints $\sum _ {t=1}^{n} X _ t X _ t^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ t X _ t^{\prime}\right]$ without the ${1}/n$ factor; read $\frac{1}{n} \sum _ {t=1}^{n} X _ t X _ t^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ t X _ t^{\prime}\right]$.

**Note (addendum).** Mathematical completion: State explicitly the second-moment hypothesis $𝔼\Vert Y _ t\Vert^2 \lt \infty$ (implied in the printed proof by 'with finite variances', and indispensable for `Theorem 14.9`; see `Theorem 15.8` for a strictly stationary counterexample with $𝔼\Vert Y _ t\Vert^2 = \infty$). *Complete proof of both claims*: Since $(Y _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\Vert Y _ t\Vert^2 \lt \infty$, `Theorem 15.8` gives $𝑸 = 𝔼[X _ t X _ t^{\prime}] \gt 0$ and identifies $𝑨 = 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}]$. Each matrix entry of $X _ t X _ t^{\prime}$, $X _ t Y _ t^{\prime}$, and $e _ t e _ t^{\prime}$ (where $e _ t = Y _ t - 𝑨^{\prime}X _ t$) is a fixed Borel-measurable function of the finite block $(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$, so by `Theorem 14.5` the sequences $(X _ t X _ t^{\prime}) _ {t \in ℤ}$, $(X _ t Y _ t^{\prime}) _ {t \in ℤ}$, $(X _ t e _ t^{\prime}) _ {t \in ℤ}$, and $(e _ t e _ t^{\prime}) _ {t \in ℤ}$ are strictly stationary and ergodic. Moreover, $𝔼\Vert X _ t\Vert _ 2^2 = 1 + p𝔼\Vert Y _ 0\Vert _ 2^2 \lt \infty$, $𝔼\Vert e _ t\Vert _ 2^2 = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$, and by Cauchy-Schwarz every entry of $X _ t X _ t^{\prime}$, $X _ t Y _ t^{\prime}$, $X _ t e _ t^{\prime}$, and $e _ t e _ t^{\prime}$ lies in $L^1(\Omega)$ (note that fourth moments of $Y _ t$ are *not* needed under ergodicity, unlike Chebyshev variance proofs in Lütkepohl (2005, Corollary 3.2.1)). Applying `Theorem 14.9` entrywise gives $\widehat{𝑸} := \frac{1}{n}\sum _ {t=1}^n X _ t X _ t^{\prime} \xrightarrow{p} 𝑸$, $\frac{1}{n}\sum _ {t=1}^n X _ t Y _ t^{\prime} \xrightarrow{p} 𝔼[X _ t Y _ t^{\prime}]$, $\frac{1}{n}\sum _ {t=1}^n X _ t e _ t^{\prime} \xrightarrow{p} 𝔼[X _ t e _ t^{\prime}] = 𝟎$, and $\frac{1}{n}\sum _ {t=1}^n e _ t e _ t^{\prime} \xrightarrow{p} \Sigma$ (in fact $ℙ$-a.s.). Because matrix inversion is continuous on the open cone of symmetric positive definite matrices containing $𝑸 \gt 0$ (`Definition (6.6 plug-in estimator)`), `Theorem 6.6` yields $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ (with $ℙ[\widehat{𝑸} \gt 0] \to 1$) and $\widehat{𝑨} = \widehat{𝑸}^{-1}(\frac{1}{n}\sum _ {t=1}^n X _ t Y _ t^{\prime}) \xrightarrow{p} 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}] = 𝑨$. Finally, substituting $\widehat{e} _ t = Y _ t - \widehat{𝑨}^{\prime}X _ t = e _ t - (\widehat{𝑨} - 𝑨)^{\prime}X _ t$ into (15.8) gives the algebraic decomposition $\widehat{\Sigma} = \frac{1}{n}\sum _ {t=1}^n e _ t e _ t^{\prime} - (\frac{1}{n}\sum _ {t=1}^n e _ t X _ t^{\prime})(\widehat{𝑨} - 𝑨) - (\widehat{𝑨} - 𝑨)^{\prime}(\frac{1}{n}\sum _ {t=1}^n X _ t e _ t^{\prime}) + (\widehat{𝑨} - 𝑨)^{\prime}\widehat{𝑸}(\widehat{𝑨} - 𝑨) \xrightarrow{p} \Sigma - 𝟎 - 𝟎 + 𝟎^{\prime}𝑸𝟎 = \Sigma$ by `Theorem 6.6`.

**Note.** The consistency argument appears in the paragraph immediately preceding the boxed statement, applying the Ergodic Theorem and Theorem 15.8. Section 15.9 Estimation. Source passage: Ch_15/Ch_15.md, lines 348-348; proof lines 334-346; manuscript p. 519.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARConsistency.lean#L297-L473). Also: [`theorem_15_9`](../../../lean/Hansen_METRICS/Ch15/VARConsistency.lean#L120-L294)

---

### Definition (15.10 vectorized VAR coefficient notation)

**Depends on:** Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator)

**Statement.**
Set

$$
    a=\mathop{\mathrm{vec}}\nolimits(𝑨)=\left(\begin{array}{c}
    a _ {1} \cr
    \vdots \cr
    a _ {m}
    \end{array}\right), \quad \hat{a}=\mathop{\mathrm{vec}}\nolimits(\widehat{𝑨})=\left(\begin{array}{c}
    \widehat{a} _ {1} \cr
    \vdots \cr
    \widehat{a} _ {m}
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: Here $a = \mathop{\mathrm{vec}}\nolimits(𝑨) = (a _ 1^{\prime}, \dots, a _ m^{\prime})^{\prime} \in ℝ^{m(mp+1)}$ stacks $𝑨 \in ℝ^{(mp+1) \times m}$ *equation by equation* (each $a _ j \in ℝ^{mp+1}$ holds the intercept and $p$ lag blocks of equation $j$), matching Chapter 11 and producing Kronecker variances of the form $\Sigma \otimes 𝑸^{-1}$. By contrast, Lütkepohl (2005, Section 3.2.1) stacks the transposed $m \times (mp + 1)$ matrix $𝑨^{\prime} = [a _ 0, 𝑨 _ 1, \dots, 𝑨 _ p]$ columnwise as $\beta := \mathop{\mathrm{vec}}\nolimits(𝑨^{\prime}) \in ℝ^{m(mp+1)}$; the two parameterizations are linked by the orthogonal commutation matrix $\beta = 𝑲 _ {mp+1,m}a$ (Magnus and Neudecker (2019, Section 3.7)), which reverses the Kronecker factors via $𝑲 _ {mp+1,m}(\Sigma \otimes 𝑸^{-1})𝑲 _ {mp+1,m}^{\prime} = 𝑸^{-1} \otimes \Sigma$.

**Note.** Section 15.10 Asymptotic Distribution. Source passage: Ch_15/Ch_15.md, lines 354-366; manuscript p. 519.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem 15.10

**Depends on:** Definition (15.7 p-th order vector autoregression and characteristic roots), Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator), Definition (15.10 vectorized VAR coefficient notation), Theorem 14.30, Theorem 11.1

**Regime.** correctly specified stationary VAR(p) with all roots of det(A(z)) outside the unit circle, martingale difference innovations E[e_t &#124; F\_{t-1}] = 0, E&#124;&#124;e_t&#124;&#124;^4 < infty, and Sigma > 0

**Delivers.** asymptotic normality sqrt(n)(a_hat - a) ->\_d N(0, V) with V = (I_m otimes Q)^{-1} Omega (I_m otimes Q)^{-1}

**Statement.**
**Theorem 15.10** Suppose that $Y _ {t}$ follows the VAR(p) model, all roots $r$ of $\mathop{\mathrm{det}}\nolimits(𝑨(z))$ satisfy $\vert r\vert\gt1, 𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0, 𝔼\left\Vert e _ {t}\right\Vert^{4}\lt\infty$, and ${\Sigma\gt0}$, then as $n \rightarrow \infty$, $\sqrt{n}(\widehat{a}-a) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ where

$$
    \begin{aligned}
    𝑽 & =\overline{𝑸}^{-1} \Omega \overline{𝑸}^{-1} \cr
    \overline{𝑸} & =𝑰 _ {m} \otimes 𝑸 \cr
    𝑸 & =𝔼\left[X _ {t} X _ {t}^{\prime}\right] \cr
    \Omega & =𝔼\left[e _ {t} e _ {t}^{\prime} \otimes X _ {t} X _ {t}^{\prime}\right] .
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "By the same analysis as in Theorem 14.30 combined with Theorem 11.1 we obtain the following."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.10): Assume explicitly that $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic (inherited from `Definition (15.7 p-th order vector autoregression and characteristic roots)`) and adapted to a filtration $(ℱ _ t) _ {t \in ℤ}$ satisfying $\sigma(e _ s : s \le t) \subseteq ℱ _ t$ with $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s. (e.g., $ℱ _ t = \sigma(e _ s : s \le t)$, under which causal invertibility in `Theorem 15.7` gives $ℱ _ {t-1} = \sigma(Y _ s : s \le t - 1)$ so $X _ t$ is $ℱ _ {t-1}$-measurable). *Proof*: By `Theorem 15.7`, $\vert r\vert \gt 1$ implies that the solution with $\sup _ t 𝔼\Vert Y _ t\Vert \lt \infty$ (the recursion on $ℤ$ also has non-stationary solutions, e.g. $Y _ t + c\lambda^{t}$ when $m = p = 1$ and $𝑨 _ 1 = \lambda \in (0, 1){}$) is $Y _ t = \mu + \sum _ {j=0}^{\infty} \Theta _ j e _ {t-j}$, which is strictly stationary and ergodic with $\Vert\Theta _ j\Vert _ 2 \le C\rho^j$ ($\rho \in (0, 1){}$). Applying `Result (Minkowski's Inequality B.34)` in $L^4(\Omega; ℝ^m)$ yields $(𝔼\Vert Y _ t\Vert _ 2^4)^{1/4} \le \Vert\mu\Vert _ 2 + \sum _ {j=0}^{\infty} \Vert\Theta _ j\Vert _ 2(𝔼\Vert e _ {t-j}\Vert _ 2^4)^{1/4} \le \Vert\mu\Vert _ 2 + \frac{C}{1 - \rho}(𝔼\Vert e _ 0\Vert _ 2^4)^{1/4} \lt \infty$, whence $𝔼\Vert X _ t\Vert _ 2^4 \le (p + 1)^3(1 + p𝔼\Vert Y _ 0\Vert _ 2^4) \lt \infty$. By `Theorem 15.8` and `Theorem 15.9`, $𝑸 = 𝔼[X _ t X _ t^{\prime}] \gt 0$ and $\widehat{𝑸} = \frac{1}{n}\sum _ {t=1}^n X _ t X _ t^{\prime} \xrightarrow{p} 𝑸$, so $ℙ[\widehat{𝑸} \gt 0] \to 1$. On $\lbrace\widehat{𝑸} \gt 0\rbrace$, $\widehat{𝑨} - 𝑨 = \widehat{𝑸}^{-1}(\frac{1}{n}\sum _ {t=1}^n X _ t e _ t^{\prime})$; applying $\mathop{\mathrm{vec}}\nolimits(𝑩𝑪) = (𝑰 _ m \otimes 𝑩)\mathop{\mathrm{vec}}\nolimits(𝑪)$ and $\mathop{\mathrm{vec}}\nolimits(X _ t e _ t^{\prime}) = e _ t \otimes X _ t$ (`Theorem A.7`) gives $\sqrt{n}(\widehat{a} - a) = (𝑰 _ m \otimes \widehat{𝑸}^{-1})\big(\frac{1}{\sqrt{n}}\sum _ {t=1}^n u _ t\big)$, where $u _ t := e _ t \otimes X _ t \in ℝ^{m(mp+1)}$. Because $u _ t$ is a measurable function of $(e _ t, e _ {t-1}, \dots)$, $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`). Since $X _ t$ is $ℱ _ {t-1}$-measurable and $𝔼\Vert u _ t\Vert _ 2^2 = 𝔼[\Vert e _ t\Vert _ 2^2\Vert X _ t\Vert _ 2^2] \le (𝔼\Vert e _ t\Vert _ 2^4𝔼\Vert X _ t\Vert _ 2^4)^{1/2} \lt \infty$, pull-out of $ℱ _ {t-1}$-measurable factors gives $𝔼[u _ t \mid ℱ _ {t-1}] = 𝔼[e _ t \mid ℱ _ {t-1}] \otimes X _ t = 0$ $ℙ$-a.s., so $(u _ t, ℱ _ t)$ is a square-integrable stationary ergodic martingale difference sequence with $𝔼[u _ t u _ t^{\prime}] = 𝔼[(e _ t \otimes X _ t)(e _ t^{\prime} \otimes X _ t^{\prime})] = 𝔼[e _ t e _ t^{\prime} \otimes X _ t X _ t^{\prime}] = \Omega \lt \infty$ (`Theorem A.7`). By the multivariate MDS CLT (`Theorem 14.11` via the Cramér-Wold device `hansen_2022_probabilitystatistics :: Theorem 8.4`, Hall and Heyde (1980, Theorem 3.2)), $\frac{1}{\sqrt{n}}\sum _ {t=1}^n u _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$. Since $𝑰 _ m \otimes \widehat{𝑸}^{-1} \xrightarrow{p} 𝑰 _ m \otimes 𝑸^{-1} = \overline{𝑸}^{-1}$ (`Theorem 6.6`), Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{a} - a) \xrightarrow{d} \mathrm{N}(0, \overline{𝑸}^{-1}\Omega\overline{𝑸}^{-1})$. Under conditional homoskedasticity $𝔼[e _ t e _ t^{\prime} \mid ℱ _ {t-1}] = \Sigma$ (Lütkepohl (2005, Proposition 3.1)), iterated expectations give $\Omega = 𝔼[𝔼[e _ t e _ t^{\prime} \mid ℱ _ {t-1}] \otimes X _ t X _ t^{\prime}] = \Sigma \otimes 𝑸$ and $𝑽 = (𝑰 _ m \otimes 𝑸^{-1})(\Sigma \otimes 𝑸)(𝑰 _ m \otimes 𝑸^{-1}) = \Sigma \otimes 𝑸^{-1}$, whereas under conditional heteroskedasticity (e.g., ARCH innovations $e _ t = \sqrt{1 + 0.5 Y _ {t-1}^2}\thinspace z _ t$ for $m = p = 1$) $\Omega \ne \Sigma \otimes 𝑸$ and naive variance $\Sigma \otimes 𝑸^{-1}$ is inconsistent.

**Note.** Under the stronger conditional homoskedasticity condition $𝔼[e _ t e _ t^{\prime} \mid ℱ _ {t-1}] = \Sigma$, the asymptotic variance simplifies to $\Omega = \Sigma \otimes 𝑸$ and $𝑽 = \Sigma \otimes 𝑸^{-1}$. Section 15.10 Asymptotic Distribution. Source passage: Ch_15/Ch_15.md, lines 370-379; manuscript p. 519.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch15/VARMartingaleLimit.lean#L36-L275). Added: the series is a solution of its recursion whose first absolute moments are bounded over time, which singles out the stationary solution. The recursion alone also has other solutions.

---

### Theorem 15.11

**Depends on:** Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator), Definition (15.10 vectorized VAR coefficient notation)

**Regime.** strictly stationary and ergodic Y_t with E&#124;&#124;Y_t&#124;&#124;^r < infty for some r > 4 and mixing coefficients satisfying sum\_{l=1}^infty alpha(l)^{1-4/r} < infty

**Delivers.** asymptotic normality sqrt(n)(a_hat - a) ->\_d N(0, V) around the linear projection vector a with long-run sandwich covariance V = (I_m otimes Q^{-1}) Omega (I_m otimes Q^{-1})

**Statement.**
**Theorem 15.11** Assume that $Y _ {t}$ is strictly stationary, ergodic, and for some $r\gt$ 4, $𝔼\left\Vert Y _ {t}\right\Vert^{r}\lt\infty$ and the mixing coefficients satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$. Let $a$ be the projection coefficient vector and $e _ {t}$ the projection error. Then as $n \rightarrow \infty$, $\sqrt{n}(\widehat{a}-a) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ where

$$
    \begin{aligned}
    & 𝑽=\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \Omega\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \cr
    & 𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right] \cr
    & \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[e _ {t-\ell} e _ {t}^{\prime} \otimes X _ {t-\ell} X _ {t}^{\prime}\right] .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.11): Note a critical omitted hypothesis in the printed statement: one must assume $𝑸 = 𝔼[X _ t X _ t^{\prime}] \gt 0$ (which follows from ${0 \lt \Sigma \lt \infty}$ by `Theorem 15.8`, as explicitly included in `Theorem 15.13`; without $𝑸 \gt 0$, e.g., i.i.d. $Y _ t = (Z _ t, Z _ t)^{\prime}$ with $Z _ t \sim \mathrm{N}(0, 1)$, all stated moment and mixing conditions hold with $\alpha(\ell) = 0$ for ${\ell \ge 1}$, yet $𝑸$ is singular and neither $a$ nor $𝑸^{-1}$ exists). *Proof* (under $𝑸 \gt 0$): Since $r \gt 4$, $𝔼\Vert Y _ t\Vert _ 2^2 \le (𝔼\Vert Y _ t\Vert _ 2^r)^{2/r} \lt \infty$, so $𝑨 = 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}]$, $a = \mathop{\mathrm{vec}}\nolimits(𝑨)$, and $e _ t = Y _ t - 𝑨^{\prime}X _ t$ are well-defined with $𝔼[X _ t e _ t^{\prime}] = 𝟎$. By `Result (Minkowski's Inequality B.34)`, $𝔼\Vert X _ t\Vert _ 2^r \lt \infty$ and $𝔼\Vert e _ t\Vert _ 2^r \le (\Vert Y _ t\Vert _ {L^r} + \Vert 𝑨^{\prime}\Vert _ 2\Vert X _ t\Vert _ {L^r})^r \lt \infty$. Set $u _ t := e _ t \otimes X _ t = \mathop{\mathrm{vec}}\nolimits(X _ t e _ t^{\prime}) \in ℝ^{m(mp+1)}$, so $𝔼[u _ t] = 𝟎$. By Cauchy-Schwarz, $𝔼\Vert u _ t\Vert _ 2^{r/2} = 𝔼[\Vert e _ t\Vert _ 2^{r/2}\Vert X _ t\Vert _ 2^{r/2}] \le (𝔼\Vert e _ t\Vert _ 2^r 𝔼\Vert X _ t\Vert _ 2^r)^{1/2} \lt \infty$ with exponent $s := r/2 \gt 2$. Because $u _ t$ is a fixed Borel-measurable function of the finite block $(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$, $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`), and its strong mixing coefficients $\alpha _ u(\ell)$ satisfy $\alpha _ u(\ell) \le \alpha(\ell - p)$ for all $\ell \ge p$ (`Theorem 14.12`). Hence $\sum _ {\ell=0}^{\infty} \alpha _ u(\ell)^{1 - 2/s} = \sum _ {\ell=0}^{p} \alpha _ u(\ell)^{1 - 4/r} + \sum _ {\ell=p+1}^{\infty} \alpha _ u(\ell)^{1 - 4/r} \le (p + 1) + \sum _ {k=1}^{\infty} \alpha(k)^{1 - 4/r} \lt \infty$. Applying the multivariate mixing CLT (`Theorem 14.15` with moment exponent $s = r/2 \gt 2$ and Cramér-Wold `hansen_2022_probabilitystatistics :: Theorem 8.4`) establishes absolute summability of $\Omega = \sum _ {\ell=-\infty}^{\infty} 𝔼[u _ {t-\ell}u _ t^{\prime}] = \sum _ {\ell=-\infty}^{\infty} 𝔼[e _ {t-\ell}e _ t^{\prime} \otimes X _ {t-\ell}X _ t^{\prime}] \ge 0$ (`Theorem A.7`) and $\frac{1}{\sqrt{n}}\sum _ {t=1}^n u _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$. Meanwhile `Theorem 14.9` and `Theorem 6.6` give $\widehat{𝑸} = \frac{1}{n}\sum _ {t=1}^n X _ t X _ t^{\prime} \xrightarrow{p} 𝑸 \gt 0$ and $(𝑰 _ m \otimes \widehat{𝑸}^{-1}) \xrightarrow{p} (𝑰 _ m \otimes 𝑸^{-1})$, so Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{a} - a) = (𝑰 _ m \otimes \widehat{𝑸}^{-1})(\frac{1}{\sqrt{n}}\sum _ {t=1}^n u _ t) \xrightarrow{d} \mathrm{N}(0, (𝑰 _ m \otimes 𝑸^{-1})\Omega(𝑰 _ m \otimes 𝑸^{-1}))$.

**Note.** Section 15.10 Asymptotic Distribution. Source passage: Ch_15/Ch_15.md, lines 400-408; manuscript p. 520.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L406-L471). Also: [`theorem_15_11`](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L177-L245)

---

### Definition (15.11 VAR covariance matrix estimators)

**Depends on:** Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator), Definition (15.10 vectorized VAR coefficient notation)

**Statement.**
The classic homoskedastic estimator of the covariance matrix for $\widehat{a}$ equals

$$
    \widehat{𝑽} _ {\widehat{a}}^{0}=\widehat{\Sigma} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (15.9)
$$

Estimators adjusted for degree-of-freedom can also be used though there is no established finite-sample justification. This variance estimator is appropriate under the assumption that the conditional expectation is correctly specified as a VAR(p) and the innovations are conditionally homoskedastic.

The heteroskedasticity-robust estimator equals

$$
    \widehat{𝑽} _ {\widehat{a}}=\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(\sum _ {t=1}^{n}\left(\widehat{e} _ {t} \widehat{e} _ {t}^{\prime} \otimes X _ {t} X _ {t}^{\prime}\right)\right)\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) . \qquad (15.10)
$$

This variance estimator is appropriate under the assumption that the conditional expectation is correctly specified as a VAR(p) but does not require that the innovations are conditionally homoskedastic.

The Newey-West estimator equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{a}} & =\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \widehat{\Omega} _ {M}\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    \widehat{\Omega} _ {M} & =\sum _ {\ell=-M}^{M} w _ {\ell} \sum _ {1 \leq t-\ell \leq n}\left(\widehat{e} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{e} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right) \cr
    w _ {\ell} & =1-\frac{\vert\ell\vert}{M+1} .
    \end{aligned}
    \qquad (15.11)
$$

The number $M$ is called the lag truncation number. An unweighted version sets $w _ {\ell}=1$. The Newey-West estimator does not require that the VAR(p) is correctly specified.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Note (printed slip).** In equations (15.10) and (15.11), the outer Kronecker factors print $𝑰 _ n \otimes (𝑿^{\prime} 𝑿)^{-1}$; read $𝑰 _ m \otimes (𝑿^{\prime} 𝑿)^{-1}$ so the matrices have dimension $m(mp + 1) \times m(mp + 1)$ and conform with the middle factor.

**Note (printed slip).** In equation (15.11), the inner sum of $\widehat{\Omega} _ M$ is indexed over $1 \leq t - \ell \leq n$; both $1 \leq t \leq n$ and $1 \leq t - \ell \leq n$ are needed so that both $(\widehat{e} _ t, X _ t)$ and $(\widehat{e} _ {t-\ell}, X _ {t-\ell})$ lie in the sample.

**Note (addendum).** Mathematical completion: Note the sample-size scaling: with $𝑿^{\prime}𝑿 = \sum _ {t=1}^n X _ t X _ t^{\prime} = n\widehat{𝑸}$, all three formulas (15.9)-(15.11) estimate the finite-sample variance of $\widehat{a}$ so that $n\widehat{𝑽} _ {\widehat{a}} \xrightarrow{p} 𝑽$ for the asymptotic covariance $𝑽$ in `Theorem 15.10` and `Theorem 15.11` (provided $𝑿^{\prime}𝑿 \gt 0$, and with $𝑰 _ m$ replacing the misprinted $𝑰 _ n$ in (15.10)-(15.11)). All three estimators are guaranteed symmetric positive semidefinite in every finite sample: for (15.9), $\widehat{\Sigma} \ge 0$ and $(𝑿^{\prime}𝑿)^{-1} \gt 0$ imply $\widehat{\Sigma} \otimes (𝑿^{\prime}𝑿)^{-1} \ge 0$; for (15.10), $\sum _ {t=1}^n (\widehat{e} _ t \otimes X _ t)(\widehat{e} _ t \otimes X _ t)^{\prime} \ge 0$; and for the Bartlett-weighted Newey-West matrix $\widehat{\Omega} _ M$ in (15.11) (summing over $1 \le t, t - \ell \le n$ with $0 \le M \lt n$), writing $\widehat{u} _ t := \widehat{e} _ t \otimes X _ t$ and using $1 - \frac{\vert\ell\vert}{M+1} = \frac{1}{2\pi(M+1)}\int _ {-\pi}^{\pi} \vert\sum _ {r=0}^M e^{-ir\omega}\vert^2 e^{i\ell\omega}\thinspace d\omega$ gives $c^{\prime}\widehat{\Omega} _ M c = \frac{1}{2\pi(M+1)}\int _ {-\pi}^{\pi} \big\vert\sum _ {r=0}^M e^{-ir\omega}\big\vert^2\thinspace\big\vert\sum _ {t=1}^n (c^{\prime}\widehat{u} _ t)e^{it\omega}\big\vert^2\thinspace d\omega \ge 0$ for all $c \in ℝ^{m(mp+1)}$, whereas the unweighted ($w _ {\ell} = 1$, $M \ge 1$) estimator can have negative eigenvalues in finite samples. Consistency $n\widehat{𝑽} _ {\widehat{a}} \xrightarrow{p} 𝑽$ holds for (15.10) under `Theorem 15.10` (`Theorem 14.9`), and for (15.11) under the hypotheses of `Theorem 15.11` plus $\sum _ {\ell=1}^{\infty}\alpha(\ell)^{1/2 - 4/r} \lt \infty$ (so $r \gt 8$), when $M = M _ n \to \infty$ with $M _ n^3/n = O(1)$ (`Theorem 14.34`; a stronger moment condition does not deliver this mixing condition); for bootstrap inference under conditional heteroskedasticity, the recursive wild bootstrap of Gonçalves and Kilian (2004, Theorem 3.1) remains valid whereas the standard i.i.d. residual bootstrap fails.

**Note.** Here $𝑿$ is the $n \times (mp + 1)$ stacked regressor matrix with rows $X _ t^{\prime}$. Stata's `var` command reports only homoskedastic standard errors from (15.9). Section 15.11 Covariance Matrix Estimation. Source passage: Ch_15/Ch_15.md, lines 414-441; manuscript p. 520-521.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030)

---

[Previous part](part_01.md) · [Next part](part_03.md)
