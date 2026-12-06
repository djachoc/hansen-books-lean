[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.18

**Depends on:** Definition 16.5

**Regime.** Vector process $Y _ t$ satisfying a $\mathop{\mathrm{VAR}}\nolimits(\infty)$ $𝑨(\mathrm{L}) Y _ t = a + e _ t$ in VECM form $\Delta Y _ t = \alpha\beta' Y _ {t-1} + \Gamma(\mathrm{L})\Delta Y _ {t-1} + a + e _ t$ with full-rank $m \times r$ matrices ${\alpha, \beta}$, root condition $\vert z\vert \geq 1 + \delta$ away from $z = 1$, $\sum _ {j=0}^\infty \Vert\Gamma _ j\Vert \lt \infty$, and full-rank $\alpha _ \perp' (𝑰 _ m - \Gamma(1))\beta _ \perp$.

**Delivers.** Converse Granger Representation Theorem: $Y _ t$ is cointegrated with cointegrating vectors $\beta$ (establishing equivalence between cointegration and VECM representation).

**Statement.**
**Theorem 16.18 Granger Representation Theorem, Part II.** Suppose that $Y _ {t}$ satisfies a $\mathop{\mathrm{VAR}}\nolimits(\infty)$ model $𝑨(\mathrm{L}) Y _ {t}=a+e _ {t}$ with VECM representation

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t}
$$

where $\beta$ and $\alpha$ are $m \times r$ and full rank. Suppose that (a) All complex solutions to $\mathop{\mathrm{det}}\nolimits(𝑨(z))=0$ are either $z=1$ or $\vert z\vert \geq 1+\delta$ for some ${\delta\gt0}$; (b) $\sum _ {j=0}^{\infty}\left\Vert\Gamma _ {j}\right\Vert\lt\infty$; (c) $\alpha _ {\perp}^{\prime}\left(𝑰 _ {m}-\Gamma(1)\right) \beta _ {\perp}$ is full rank where $\alpha _ {\perp}$ and $\beta _ {\perp}$ lie in the null spaces of $\alpha$ and $\beta$. Then $Y _ {t}$ is cointegrated with cointegrating vectors $\beta$.

**Proof.**
Write the VECM as $\Gamma^{\ast}(\mathrm{\nobreakspace L}) \Delta Y _ {t}-\alpha \beta^{\prime} Y _ {t-1}=a+e _ {t}$ where $\Gamma^{\ast}(z)=𝑰 _ {m}-\Gamma(z)$. Set $\bar{\alpha}=\alpha\left(\alpha^{\prime} \alpha\right)^{-1 / 2}$ and orthonormal $H=\left[\bar{\alpha}, \alpha _ {\perp}\right]$. Assume that $\left[\beta, \beta _ {\perp}\right]$ is orthonormal. Define $Z _ {t}=\beta^{\prime} Y _ {t}$ and $U _ {t}=\beta _ {\perp}^{\prime} \Delta Y _ {t}$. Our goal is to show that $\left(Z _ {t}, U _ {t}\right)$ is $I(0)$ which is the same as showing that $Y _ {t}$ is cointegrated with cointegrating vectors $\beta$.

Premultiplying the VECM model by $H^{\prime}$ we find the system

$$
    H^{\prime}\left(\Gamma^{\ast}(\mathrm{\nobreakspace L}) \Delta Y _ {t}-\alpha \beta^{\prime} Y _ {t-1}\right)=H^{\prime} a+H^{\prime} e _ {t} .
$$

Using the identity $𝑰 _ {m}=\beta \beta^{\prime}+\beta _ {\perp} \beta _ {\perp}^{\prime}$ we see that $\Delta Y _ {t}=\beta \Delta Z _ {t}+\beta _ {\perp} U _ {t}$. Making this substitution and setting $\bar{a}=H^{\prime} a v _ {t}=H^{\prime} e _ {t}$ we obtain the system

$$
    𝑫(\mathrm{L})\binom{Z _ {t}}{U _ {t}}=\bar{a}+v _ {t}
$$

where

$$
    𝑫(z)=\left[\begin{array}{cc}
    \bar{\alpha}^{\prime} \Gamma^{\ast}(z) \beta(1-z)-𝑰 _ {m} & \bar{\alpha}^{\prime} \Gamma^{\ast}(z) \beta _ {\perp} \cr
    \alpha _ {\perp}^{\prime} \Gamma^{\ast}(z) \beta(1-z) & \alpha _ {\perp}^{\prime} \Gamma^{\ast}(z) \beta _ {\perp}
    \end{array}\right] .
$$

We now show that this is a stationary system. First, note that

$$
    𝑫(1)=\left[\begin{array}{cc}
    -𝑰 _ {m} & \bar{\alpha}^{\prime} \Gamma^{\ast}(1) \beta _ {\perp} \cr
    0 & \alpha _ {\perp}^{\prime} \Gamma^{\ast}(1) \beta _ {\perp}
    \end{array}\right]
$$

which is full rank under the assumption that $\alpha _ {\perp}^{\prime} \Gamma^{\ast}(1) \beta _ {\perp}$ is full rank. That means that $\mathop{\mathrm{det}}\nolimits(𝑫(z))=0$ has no solutions $z=1$. Second, $𝑫(z)$ relates to $𝑨(z)$ by the relationship

$$
    𝑫(z)=H^{\prime} 𝑨(z)\left[\beta, \beta _ {\perp}(1-z)\right] .
$$

Thus the solutions $z \neq 1$ to

$$
    \mathop{\mathrm{det}}\nolimits(𝑫(z))=\mathop{\mathrm{det}}\nolimits(H) \mathop{\mathrm{det}}\nolimits(𝑨(z)) \mathop{\mathrm{det}}\nolimits\left(\left[\beta, \beta _ {\perp}(1-z)\right]\right)=0
$$

are all solutions to $\mathop{\mathrm{det}}\nolimits(𝑨(z))=0$, which all satisfy $\vert z\vert \geq 1+\delta$ by assumption. Thus $𝑫(z)$ is invertible with summable moving average coefficient matrices. This implies the VAR system for ( $Z _ {t}, U _ {t}$ ) is stationary.

As discussed above, this shows that $\left(Z _ {t}, U _ {t}\right)$ is a stationary process and hence $Y _ {t}$ is cointegrated with cointegrating vector $\beta$.

**Note (printed slip).** The commentary following the theorem states 'The condition that $\alpha _ \perp' \Gamma(1) \beta _ \perp$ is full rank is necessary', omitting $𝑰 _ m$; read $\alpha _ \perp' (𝑰 _ m - \Gamma(1)) \beta _ \perp$ as in condition (c) of the theorem.

**Note (printed slip).** In the proof, the $(1, 1)$ block of $𝑫(z)$ and $𝑫(1)$ prints $-𝑰 _ m$ (which has dimension $m \times m$ rather than $r \times r$); premultiplying $-\alpha\beta' Y _ {t-1}$ by $\bar{\alpha}' = (\alpha'\alpha)^{-1/2}\alpha'$ yields $-(\alpha'\alpha)^{1/2} z$ in $𝑫(z)$ and $-(\alpha'\alpha)^{1/2}$ in $𝑫(1)$, an $r \times r$ nonsingular matrix since $\alpha$ has full column rank $r$.

**Note (addendum).** Mathematical completion: Assume $e _ {t} \in ℝ^{m}$ is mean-zero white noise with *positive-definite* covariance matrix $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \gt 0$ (if $\Sigma = 0$, $Y _ {t}$ is deterministic and not $I(1)\text{/}I(0){}$), $0 \lt r \lt m$, and note that $\alpha _ {\perp}, \beta _ {\perp} \in ℝ^{m \times (m - r)}$ are full-column-rank matrices spanning $\ker(\alpha^{\prime})$ and $\ker(\beta^{\prime})$ ($\alpha^{\prime}\alpha _ {\perp} = 0$, $\beta^{\prime}\beta _ {\perp} = 0$). Three completions make the converse Granger Representation proof 100% rigorous (Johansen (1991, Theorem 4.1), Johansen (1995, Theorem 4.2), Lütkepohl (2005, Proposition 6.1)): (1) *Exact* $𝑫(z)$ *formula and Wiener–Lévy inversion*: Since $\Delta Y _ {t} = \beta(1 - \mathrm{L})Z _ {t} + \beta _ {\perp}U _ {t}$ and $\bar{\alpha}^{\prime}\alpha\beta^{\prime}Y _ {t-1} = (\alpha^{\prime}\alpha)^{1/2}\mathrm{L}Z _ {t}$ while $\alpha _ {\perp}^{\prime}\alpha = 0$, the $(1, 1)$ block of $𝑫(z)$ is $\bar{\alpha}^{\prime}\Gamma^{\ast}(z)\beta(1 - z) - (\alpha^{\prime}\alpha)^{1/2}z$ (an $r \times r$ matrix, evaluating at $z = 1$ to $-(\alpha^{\prime}\alpha)^{1/2}$, nonsingular since $\mathop{\mathrm{rank}}\nolimits(\alpha) = r$), where $\Gamma^{\ast}(z) := 𝑰 _ {m} - \Gamma(z)z$ (noting $\Gamma(\mathrm{L})$ in the VECM multiplies $\Delta Y _ {t-1} = \mathrm{L}\Delta Y _ {t}$, so $\Gamma^{\ast}(1) = 𝑰 _ {m} - \Gamma(1)$!). Moreover, because $𝑨(z) = \Gamma^{\ast}(z)(1 - z) - \alpha\beta^{\prime}z$ satisfies $𝑨(z)\beta = \Gamma^{\ast}(z)\beta(1 - z) - \alpha(\beta^{\prime}\beta)z = \Gamma^{\ast}(z)\beta(1 - z) - \alpha z$ (using orthonormal $[\beta, \beta _ {\perp}]$, so $\beta^{\prime}\beta = 𝑰 _ {r}$ and $\beta^{\prime}\beta _ {\perp} = 0$) and $𝑨(z)\beta _ {\perp} = \Gamma^{\ast}(z)\beta _ {\perp}(1 - z)$, we have the exact identity $H^{\prime}𝑨(z)[\beta,\thinspace \beta _ {\perp}] = 𝑫(z)\mathop{\mathrm{diag}}\nolimits(𝑰 _ {r},\thinspace (1 - z)𝑰 _ {m-r})$ (note $(1 - z)$ sits on the *right* of $𝑫(z)$, not inside $[\beta, \beta _ {\perp}(1 - z)]$!). Taking determinants for $z \ne 1$ gives $\det(H)\det(𝑨(z))\det([\beta, \beta _ {\perp}]) = (1 - z)^{m-r}\det 𝑫(z)$, so every root $z \ne 1$ of $\det 𝑫(z) = 0$ satisfies $\det 𝑨(z) = 0$, hence $\vert z\vert \ge 1 + \delta$ by (a), while at $z = 1$, $\det 𝑫(1) = \det(-(\alpha^{\prime}\alpha)^{1/2})\det(\alpha _ {\perp}^{\prime}(𝑰 _ {m} - \Gamma(1))\beta _ {\perp}) \ne 0$ by (c). Since $\sum _ {j=0}^{\infty}\Vert\Gamma _ {j}\Vert \lt \infty$ by (b), $𝑫(z)$ has absolutely summable coefficients and no roots on $\lbrace\vert z\vert \le 1\rbrace$, so by the matrix Wiener–Lévy theorem (Bhatia (2007) / Hannannan (1970), or `Theorem 15.3` for finite-order VECM) $𝑫(z)^{-1} = \sum _ {j=0}^{\infty}\Psi _ {j}z^{j}$ satisfies $\sum _ {j=0}^{\infty}\Vert\Psi _ {j}\Vert \lt \infty$. (2) *Full-rank* $I(0)$ *(not merely stationarity!)*: `Definition 16.5` requires $(Z _ {t}, U _ {t})$ to have *positive-definite* long-run covariance (`Definition 16.3`): from $(Z _ {t}^{\prime}, U _ {t}^{\prime})^{\prime} = 𝑫(1)^{-1}\bar{a} + 𝑫(\mathrm{L})^{-1}H^{\prime}e _ {t}$, its long-run covariance matrix is $𝑫(1)^{-1}H^{\prime}\Sigma H𝑫(1)^{-1\prime} \gt 0$ because $\det 𝑫(1) \ne 0$, $H$ is orthogonal, and ${\Sigma \gt 0}$! Explicitly inverting upper-block-triangular $𝑫(1)$ also yields Johansen's closed-form common-trends impact matrix $\Theta(1) = \boldsymbol{\Xi} := \beta _ {\perp}\bigl[\alpha _ {\perp}^{\prime}(𝑰 _ {m} - \Gamma(1))\beta _ {\perp}\bigr]^{-1}\alpha _ {\perp}^{\prime}$ (Lütkepohl (2005, Proposition 6.1)). (3) *Counterexample when condition (c) fails (*$I(2)$ *trap)*: In $m = 2, r = 1$ with $\alpha = (-1, 0)^{\prime}$, $\beta = (1, 0)^{\prime}$, $\Gamma(z) = \bigl[\substack{0\cr 0}\mkern4mu \substack{-1\cr 1}\bigr]$ ($p = 2$: $\Delta Y _ {1t} = -Y _ {1,t-1} + \Delta Y _ {2,t-1} + e _ {1t}$, $\Delta^{2}Y _ {2t} = e _ {2t}$), $\alpha _ {\perp} = \beta _ {\perp} = (0, 1)^{\prime}$ gives $\alpha _ {\perp}^{\prime}(𝑰 _ {2} - \Gamma(1))\beta _ {\perp} = 0$, and $Y _ {2t} \sim I(2)$ while $Y _ {1t} = \Delta Y _ {2,t-1} + I(0) \sim I(1)$, violating cointegration under `Definition 16.5`! **Solution-selection correction.** The inverse-filter step selects the bounded causal solution of the rotated system. A two-sided version can impose a uniform $L^2$ bound on the pair $(\beta^\prime Y _ t,\beta _ \perp^\prime\Delta Y _ t)$, which eliminates homogeneous solutions of the stable rotated recurrence. For a counterexample to the unrestricted recurrence, take $m=2$, $r=1$, $\alpha=-e _ 1/2$, $\beta=e _ 1$, $\alpha _ \perp=\beta _ \perp=e _ 2$, $\Gamma=0$, and $a=0$. With iid centered identity-covariance innovations $\xi _ t$, set $Y _ {1t}=\sum _ {j\ge0}2^{-j}\xi _ {1,t-j}+2^{-t}$ and let $Y _ {2t}$ be the bilateral integral of $\xi _ {2t}$ anchored at zero. The determinant is $(1-z/2)(1-z)$ and the complementary matrix equals one. Each $Y _ t$ is square-integrable, yet $𝔼[\beta^\prime Y _ t]=2^{-t}$, so the required stationary block fails.

**Note.** Section 16.17 Cointegration. Source passage: Ch_16/Ch_16.md, lines 1037-1043; proof lines 1626-1672; manuscript p. 582.

**Note (references).** (1) Bhatia, Rajendra (2007): *Positive Definite Matrices*, Princeton University Press. · [DOI 10.1515/9781400827787](https://doi.org/10.1515/9781400827787) · [ISBN 0-691-12918-5](https://openlibrary.org/books/OL7759342M) (2) Hannan, Edward J. (1970): *Multiple Time Series*, Wiley. · [DOI 10.1002/9780470316429](https://doi.org/10.1002/9780470316429) · [ISBN 0-471-34805-8](https://openlibrary.org/isbn/0471348058) (3) Johansen, Soren (1991): “Estimation and hypothesis testing of cointegration vectors in the presence of linear trend,” *Econometrica*, 59, 1551-1580. · [DOI 10.2307/2938278](https://doi.org/10.2307/2938278) (4) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (5) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch16/GrangerVECM.lean#L53-L212). Added: the rotated process is the bounded stationary solution of its recursion. The recursion alone also has a solution with a deterministic part whose mean changes over time.
