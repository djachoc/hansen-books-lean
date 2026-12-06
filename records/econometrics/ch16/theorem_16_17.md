[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.17

**Depends on:** Assumption 16.1, Theorem 16.2, Definition 16.5, Theorem 15.2, Theorem 15.3

**Regime.** Cointegrated non-deterministic $m \times 1$ process $Y _ t$ with $m \times r$ cointegrating matrix $\beta$ satisfying the 1-summability condition (16.1) (plus invertibility/rank conditions in Parts 3-5).

**Delivers.** Granger Representation Theorem: reduced-rank Wold sum $\Theta(1) = \beta _ \perp \eta'$ and drift $\theta = \beta _ \perp \gamma$, common-trend Beveridge-Nelson representation (16.17), convergent $\mathop{\mathrm{VAR}}\nolimits(\infty)$ (16.18), and vector error-correction representations (16.19) and (16.20).

**Statement.**
**Theorem 16.17 Granger Representation Theorem.** If non-deterministic $Y _ {t} \in$ $ℝ^{m}$ is cointegrated with $m \times r$ cointegrating vectors $\beta$ and (16.1) holds, then

1. The coefficients of the Wold representation

$$
    \Delta Y _ {t}=\theta+\Theta(\mathrm{L}) e _ {t} \qquad (16.16)
$$

satisfy $\Theta(1)=\beta _ {\perp} \eta^{\prime}$ and $\theta=\beta _ {\perp} \gamma$ for some full-rank $m \times(m-r)$ matrix $\eta$ and some $(m-r) \times 1 \gamma$.

2. The Beveridge-Nelson decomposition of $Y _ {t}$ is

$$
    Y _ {t}=\beta _ {\perp}\left(\gamma t+\eta^{\prime} S _ {t}\right)+U _ {t}+V _ {0} \qquad (16.17)
$$

where $S _ {t}=\sum _ {i=1}^{t} e _ {t}, U _ {t}=\Theta^{\ast}(\mathrm{\nobreakspace L}) e _ {t}$ is a stationary linear process, and $V _ {0}=$ $Y _ {0}-U _ {0}$ is an initial condition.

3. Suppose that (a) all complex solutions to $\mathop{\mathrm{det}}\nolimits(\Theta(z))=0$ are either $z=1$ or $\vert z\vert \geq 1+\delta$ for some ${\delta\gt0}$; (b) $\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}$ is full rank, where $\eta _ {\perp}$ is a full rank $m \times r$ matrix such that $\eta^{\prime} \eta _ {\perp}=0$. Then $Y _ {t}$ has the (infinite-order) convergent VAR representation

$$
    𝑨(\mathrm{L}) Y _ {t}=a+e _ {t} \qquad (16.18)
$$

where the coefficients satisfy $𝑨(1)=-\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime}$. All complex solutions to $\mathop{\mathrm{det}}\nolimits(𝑨(z))=0$ are either $z=1$ or $\vert z\vert \geq 1+\delta$ for some ${\delta\gt0}$.

4. Under the assumptions of part 3 plus $\sum _ {j=0}^{\infty}\left\Vert\sum _ {k=0}^{\infty} k \Theta _ {j+k}\right\Vert^{2}\lt\infty$ the VAR representation can be written in error-correction form

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t} \qquad (16.19)
$$

where $\Gamma(\mathrm{L})$ is a lag polynomial with absolutely summable coefficient matrices and $\alpha=-\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1}$.

5. If $\theta=0$ in the Wold representation (16.16) then $\gamma=0$ in (16.17) so there is no linear trend in (16.17). The intercept in (16.18) and (16.19) equals $a=\alpha \mu$ where $\mu$ is $r \times 1$. Equation (16.19) can be written as

$$
    \Delta Y _ {t}=\alpha\left(\beta^{\prime} Y _ {t-1}+\mu\right)+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+e _ {t} . \qquad (16.20)
$$

**Referenced equations:**

$$
    \sum _ {j=0}^{\infty}\left\Vert\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell}\right\Vert\lt\infty . \qquad (16.1)
$$

**Proof.**


**Part 1**: The definition of cointegration implies that $\Delta Y _ {t}$ is stationary with a finite covariance matrix. By the multivariate Wold representation (Theorem 15.2), $\Delta Y _ {t}=\theta+\Theta(\mathrm{L}) e _ {t}$ with the errors white noise. Premultiplication by $\beta^{\prime}$ yields $\beta^{\prime} \Delta Y _ {t}=\beta^{\prime} \theta+\beta^{\prime} \Theta(\mathrm{L}) e _ {t}$ which has long-run variance $\beta^{\prime} \Theta(1) \Sigma \Theta(1)^{\prime} \beta$ where $\Sigma$ is the covariance matrix of $e _ {t}$. The assumption that $\beta^{\prime} Y _ {t}$ is $I(0)$ implies that $\beta^{\prime} \theta=0$ (else $\beta^{\prime} Y _ {t}$ will have a time trend). This implies $\theta$ lies in the range space of $\beta _ {\perp}$, hence $\theta=\beta _ {\perp} \gamma$ for some $\gamma$. Also, the assumption that $\beta^{\prime} Y _ {t}$ is $I(0)$ implies that $\beta^{\prime} \Delta Y _ {t}$ is $I(-1)$, which implies that its long-run covariance matrix equals zero. This implies that $\beta^{\prime} \Theta(1)=0$ and hence $\Theta(1)=\beta _ {\perp} \eta^{\prime}$ for some matrix $\eta$. The assumption that $\beta _ {\perp}^{\prime} \Delta Y _ {t}$ is $I(0)$ implies that $\beta _ {\perp}^{\prime} \Theta(1) \Sigma \Theta(1)^{\prime} \beta _ {\perp}\gt0$ which implies that $\Theta(1)$ must have rank $m-r$ and hence so does the matrix $\eta$.

**Part 2**: The Beveridge-Nelson decomposition plus $\Theta(1)=\beta _ {\perp} \eta^{\prime}$ implies $\Theta(\mathrm{L})=\beta _ {\perp} \eta^{\prime}+\Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})$. Applied to the Wold representation we obtain $\Delta Y _ {t}=\beta _ {\perp} \gamma+\beta _ {\perp} \eta^{\prime} e _ {t}+\Theta^{\ast}(\mathrm{\nobreakspace L}) \Delta e _ {t}$. Summing we find the stated representation.

**Part 3**: Without loss of generality assume that $H=\left[\beta, \beta _ {\perp}\right]$ is orthonormal. Also define the orthonormal matrix $H _ {\eta}=\left[\eta _ {\perp}, \bar{\eta}\right]$ where $\bar{\eta}=\eta\left(\eta^{\prime} \eta\right)^{-1 / 2}$. Define $X _ {t}=H^{\prime} Y _ {t}$. The Wold representation implies $\Delta X _ {t}=$ $\binom{0}{\gamma}+𝑪(\mathrm{L}) e _ {t}$ where using the Beveridge-Nelson decomposition

$$
    𝑪(\mathrm{L})=H^{\prime}\left(\beta _ {\perp} \eta^{\prime}+\Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})\right)=\binom{\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})}{\eta^{\prime}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})} .
$$

Partition $X _ {t}=\left(X _ {1 t}, X _ {2 t}\right)$ comformably with $H$. We see that

$$
    \binom{\Delta X _ {1 t}}{\Delta X _ {2 t}}=\binom{\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L}) e _ {t}}{\gamma+\eta^{\prime} e _ {t}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L}) e _ {t}} .
$$

Summing the first equation we obtain

$$
    \binom{X _ {1 t}}{\Delta X _ {2 t}}=\binom{\mu}{\gamma}+𝑫(\mathrm{L}) H _ {\eta}^{\prime} e _ {t} \qquad (16.28)
$$

where $\mu=X _ {1,0}-\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) e _ {0}$ and

$$
    𝑫(\mathrm{L})=\binom{\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})}{\eta^{\prime}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})} H _ {\eta}=\left(\begin{array}{cc}
    \beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \eta _ {\perp} & \beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \bar{\eta} \cr
    \beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \eta _ {\perp}(1-\mathrm{L}) & \left(\eta^{\prime} \eta\right)^{1 / 2}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \bar{\eta}(1-\mathrm{L})
    \end{array}\right) .
$$

This is an invertible matrix polynomial. To see this, first observe that

$$
    𝑫(1)=\left(\begin{array}{cc}
    \beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp} & \beta^{\prime} \Theta^{\ast}(1) \bar{\eta} \cr
    0 & \left(\eta^{\prime} \eta\right)^{1 / 2}
    \end{array}\right)
$$

which is full rank under the assumption that $\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}$ is full rank. This means that $\mathop{\mathrm{det}}\nolimits(𝑫(z))$ has no unit roots. Second, (16.28) and the definition of $X _ {t}$ imply that

$$
    𝑫(z)=\left(\begin{array}{cc}
    1-z & 0 \cr
    0 & 1
    \end{array}\right) H \Theta(z) H _ {\eta} .
$$

Since $H$ and $H _ {\eta}$ are full rank this implies that the solutions to $\mathop{\mathrm{det}}\nolimits(𝑫(z))=0$ are solutions to $\mathop{\mathrm{det}}\nolimits(\Theta(z))=0$ and hence satisfy $\vert z\vert \geq 1+\delta$ (because $z \neq 1$ ) by the assumption on $\Theta(z)$. Together we have shown that $𝑫(\mathrm{L})$ is invertible. Thus (16.28) implies

$$
    H _ {\eta} 𝑫(\mathrm{L})^{-1}\binom{X _ {1 t}}{\Delta X _ {2 t}}=a+e _ {t} \qquad (16.29)
$$

where

$$
    a=H _ {\eta} 𝑫(1)^{-1}\binom{\mu}{\gamma} .
$$

(16.29) is a VAR representation for ( $\beta^{\prime} Y _ {t}, \beta _ {\perp}^{\prime} \Delta Y _ {t}$ ) with all roots satisfying $\vert z\vert \geq 1+\delta$. This implies a VAR representation for $Y _ {t}$ which is equation (16.18) with

$$
    𝑨(z)=H _ {\eta} 𝑫(z)^{-1}\binom{\beta^{\prime}}{\beta _ {\perp}^{\prime}(1-z)} .
$$

By partitioned matrix inversion we calculate

$$
    \begin{aligned}
    𝑨(1) & =H _ {\eta} 𝑫(1)^{-1}\binom{\beta^{\prime}}{0} \cr
    & =\left[\eta _ {\perp}, \bar{\eta}\right]\left(\begin{array}{cc}
    \left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} & -\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime} \Theta^{\ast}(1) \eta \cr
    0 & \left(\eta^{\prime} \eta\right)^{-1 / 2}
    \end{array}\right)\binom{\beta^{\prime}}{0} \cr
    & =\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime} \cr
    & =-\alpha \beta^{\prime} .
    \end{aligned}
$$

as claimed.

**Part 4**. Under the assumption $\sum _ {j=0}^{\infty}\left\Vert\sum _ {k=0}^{\infty} k \Theta _ {j+k}\right\Vert^{2}\lt\infty$, Theorem 15.3 implies that the coefficients $𝑨 _ {k}^{\ast}=$ $\sum _ {j=0}^{\infty} 𝑨 _ {j+k}$ are absolutely summable. We can then apply the Beveridge-Nelson decomposition $𝑨(z)=$ $𝑨(1)+𝑨^{\ast}(z)(1-z)$. Applying $𝑨(1)=-\alpha \beta^{\prime}$ and a little rewriting yields

$$
    𝑨(z)=𝑰 _ {m}(1-z)-\alpha \beta^{\prime} z-\left(𝑰 _ {m}+\alpha \beta^{\prime}-𝑨^{\ast}(z)\right)(1-z) .
$$

Applied to (16.18) we obtain the stated result with $\Gamma(\mathrm{L})=𝑰 _ {m}+\alpha \beta^{\prime}-𝑨^{\ast}(z)$. The coefficients of $\Gamma(\mathrm{L})$ are absolutely summable because the coefficients $𝑨 _ {k}^{\ast}$ are.

**Part 5**. The assumption $\theta=0$ direct implies $\gamma=0$. This implies

$$
    \begin{aligned}
    a & =H _ {\eta} 𝑫(1)^{-1}\binom{\mu}{0} \cr
    & =\left[\eta _ {\perp}, \bar{\eta}\right]\left(\begin{array}{cc}
    \left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} & -\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime} \Theta^{\ast}(1) \eta \cr
    0 & \left(\eta^{\prime} \eta\right)^{-1 / 2}
    \end{array}\right)\binom{\mu}{0} \cr
    & =\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \mu \cr
    & =\alpha \mu
    \end{aligned}
$$

as claimed.

**Note (printed slip).** Part 2 prints $S _ t = \sum _ {i=1}^t e _ t$ with summand subscript $t$ instead of the summation index $i$; read $S _ t = \sum _ {i=1}^t e _ i$.

**Note (printed slip).** Part 3 prints $𝑨(1) = -\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1} \beta'$ with a leading minus sign, whereas partitioned inversion of $𝑫(1)$ in Part 3 of the proof yields $𝑨(1) = +\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1} \beta' = -\alpha \beta'$ (matching $\alpha = -\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1}$ in Part 4 and $𝑨(1) = -\alpha\beta'$ in $\Delta Y _ t = \alpha\beta' Y _ {t-1} + \Gamma(\mathrm{L})\Delta Y _ {t-1} + a + e _ t$); in Part 4 of the proof $\Gamma(\mathrm{L}) = 𝑰 _ m + \alpha\beta' - 𝑨^\ast(z)$ mixes $\mathrm{L}$ and $z$ and omits the lag shift $z$, and in Part 5 of the proof $\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1} \mu$ equals $-\alpha\mu$ rather than $+\alpha\mu$ (absorbing the sign into $\mu$).

**Note (printed slip).** The commentary on Part 2 states that cointegrated $Y _ t$ possesses $r$ 'unit roots and linear trends' and $m - r$ 'stationary processes'; since $\beta$ is $m \times r$ and $\beta _ \perp$ is $m \times (m - r)$, the counts are reversed: $Y _ t$ has $m - r$ common unit-root/trend components and $r$ stationary cointegrating relations.

**Note (addendum).** Mathematical completion: Making all five parts of the Granger Representation Theorem (Engle and Granger (1987), Johansen (1991, Theorem 4.1), Johansen (1995, Theorem 4.5)) completely rigorous in Lean 4 requires five algebraic/analytic verifications: (1) *Part 1 (*$\Delta Y _ {t}$ *stationarity and Wold preconditions)*: Because $H := [\beta, \beta _ {\perp}] \in \mathrm{GL} _ {m}(ℝ)$ is nonsingular and both $Z _ {t} := \beta^{\prime}Y _ {t}$ (hence $\Delta Z _ {t} = (1 - \mathrm{L})Z _ {t}$) and $U _ {2t} := \beta _ {\perp}^{\prime}\Delta Y _ {t}$ are weakly stationary, $\Delta Y _ {t} = (H^{\prime})^{-1}(\Delta Z _ {t}^{\prime}, U _ {2t}^{\prime})^{\prime}$ is weakly stationary with finite covariance; assuming $\Delta Y _ {t}$ is purely non-deterministic up to its constant mean $\theta = 𝔼[\Delta Y _ {t}]$ with *nonsingular* Wold innovation covariance $\Sigma = \mathop{\mathrm{var}}\nolimits[e _ {t}] \gt 0$ (`Theorem 15.2`), zero long-run covariance $\beta^{\prime}\Theta(1)\Sigma\Theta(1)^{\prime}\beta = 0$ implies $\Sigma^{1/2}\Theta(1)^{\prime}\beta = 0 \implies \beta^{\prime}\Theta(1) = 0$ (note ${\Sigma \gt 0}$ is essential here: if $\Sigma$ were singular, $\beta^{\prime}\Theta(1)$ could be nonzero on $\ker(\Sigma)$!), hence $\mathop{\mathrm{col}}\nolimits(\Theta(1)) \subset \ker(\beta^{\prime}) = \mathop{\mathrm{col}}\nolimits(\beta _ {\perp})$, i.e. $\Theta(1) = \beta _ {\perp}\eta^{\prime}$, and full-rank $I(0)$ of $\beta _ {\perp}^{\prime}\Delta Y _ {t}$ (`Definition 16.3`, $\beta _ {\perp}^{\prime}\Theta(1)\Sigma\Theta(1)^{\prime}\beta _ {\perp} = (\beta _ {\perp}^{\prime}\beta _ {\perp})\eta^{\prime}\Sigma\eta(\beta _ {\perp}^{\prime}\beta _ {\perp}) \gt 0$) forces $\mathop{\mathrm{rank}}\nolimits(\eta) = m - r$. (2) *Part 3 (transpose in* $𝑫(z)$ *factorization and Wiener–Lévy invertibility)*: In (16.28), $\mu = X _ {1,0} - \beta^{\prime}\Theta^{\ast}(\mathrm{L})e _ {0}$ must be an a.s. constant (not necessarily ${0}$) by stationarity, so that $X _ {1t} = \mu + \beta^{\prime}\Theta^{\ast}(\mathrm{L})e _ {t}$ has $\mu = 𝔼[\beta^{\prime}Y _ {t}]$; in the display relating $𝑫(z)$ to $\Theta(z)$, correct two printed slips: $H^{\prime}$ (not $H$) premultiplies $\Theta(z)$, and $(1 - z)^{-1}𝑰 _ {r}$ (not $(1 - z)𝑰 _ {r}$) scales the top $r$ rows, i.e. $\mathop{\mathrm{diag}}\nolimits((1 - z)𝑰 _ {r}, 𝑰 _ {m-r})𝑫(z) = H^{\prime}\Theta(z)H _ {\eta}$! Thus for every $z \in ℂ \setminus \lbrace1\rbrace$, $\det 𝑫(z) = 0 \iff \det\Theta(z) = 0 \implies \vert z\vert \ge 1 + \delta$, while at $z = 1$, $\det 𝑫(1) = \det(\beta^{\prime}\Theta^{\ast}(1)\eta _ {\perp})\det((\eta^{\prime}\eta)^{1/2}) \ne 0$ by assumption 3(b) (which rules out $I(2)$ roots at $z = 1$!). Since $\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert \lt \infty$ by (16.1), the entries of $𝑫(z)$ have absolutely summable power series and $\det 𝑫(z) \ne 0$ on $\lbrace\vert z\vert \le 1\rbrace$, so the matrix Wiener–Lévy theorem (or analyticity on $\lbrace\vert z\vert \lt 1 + \delta\rbrace$ when $\Theta(z)$ itself is analytic on $\lbrace\vert z\vert \lt 1 + \delta\rbrace$, cf. `Theorem 15.3`) gives $𝑫(z)^{-1} = \sum _ {j=0}^{\infty}𝑭 _ {j}z^{j}$ with $\sum _ {j=0}^{\infty}\Vert 𝑭 _ {j}\Vert \lt \infty$, hence $𝑨(z) = H _ {\eta}𝑫(z)^{-1}\bigl(\substack{\beta^{\prime}\cr \beta _ {\perp}^{\prime}(1 - z)}\bigr)$ has absolutely summable coefficients with $𝑨(0) = H _ {\eta}𝑫(0)^{-1}H^{\prime} = \Theta(0)^{-1} = 𝑰 _ {m}$, $𝑨(1) = +\eta _ {\perp}(\beta^{\prime}\Theta^{\ast}(1)\eta _ {\perp})^{-1}\beta^{\prime} = -\alpha\beta^{\prime}$ (fixing the extra minus sign in Part 3's statement; also in the partitioned $𝑫(1)^{-1}$ display of the Part 3 proof the $(1, 2)$ block of $𝑫(1)^{-1}$ ends with $\bar{\eta}(\eta^{\prime}\eta)^{-1/2}$ rather than $\eta$), and $\det 𝑨(z) = \pm(1 - z)^{m-r}/\det 𝑫(z)$ has exact root multiplicity $m - r$ at $z = 1$ and all other roots in $\lbrace\vert z\vert \ge 1 + \delta\rbrace$. (3) *Part 4 (exact lag-shifted VECM identity)*: Writing $𝑨(z) = 𝑰 _ {m} - \sum _ {j=1}^{\infty}𝑨 _ {j}^{\mathrm{lev}}z^{j}$ (note $𝑨(z)$ has constant term $𝑰 _ {m}$ and $𝑨(1) = -\alpha\beta^{\prime}$), the exact polynomial identity matching (16.19) $\Delta Y _ {t} = \alpha\beta^{\prime}Y _ {t-1} + \Gamma(\mathrm{L})\Delta Y _ {t-1} + a + e _ {t}$ is $𝑨(z) = 𝑰 _ {m}(1 - z) - \alpha\beta^{\prime}z - \Gamma(z)z(1 - z)$, where $\Gamma(z) = \sum _ {k=0}^{\infty}\Gamma _ {k}z^{k}$ has coefficients $\Gamma _ {k} = -\sum _ {j=k+2}^{\infty}𝑨 _ {j}^{\mathrm{lev}} = \sum _ {j=k+2}^{\infty}𝑨 _ {j}$ ($𝑨 _ {j}$ the $z^{j}$-coefficient of $𝑨(z)$ for $j \ge 1$). Under 1-summability $\sum _ {j=1}^{\infty}j\Vert\Theta _ {j}\Vert \lt \infty$ plus 2-summability $\sum _ {j=1}^{\infty}j^{2}\Vert\Theta _ {j}\Vert \lt \infty$ (stronger/cleaner than the printed $L^{2}$ tail condition, or via `Theorem 15.3` when $\Theta(z)$ is analytic on $\lbrace\vert z\vert \lt 1 + \delta\rbrace$ so $\Vert 𝑨 _ {j}\Vert$ decays exponentially!), $\sum _ {k=0}^{\infty}\Vert\Gamma _ {k}\Vert \le \sum _ {j=2}^{\infty}(j - 1)\Vert 𝑨 _ {j}\Vert \lt \infty$. (4) *Part 5*: When $\theta = 0$, $\beta _ {\perp}\gamma = 0 \implies \gamma = 0$ (since $\beta _ {\perp}$ has full column rank), and $a = H _ {\eta}𝑫(1)^{-1}(\mu^{\prime}, 0)^{\prime} = \eta _ {\perp}(\beta^{\prime}\Theta^{\ast}(1)\eta _ {\perp})^{-1}\mu = -\alpha\mu$ (so (16.20) holds with $\widetilde{\mu} := -\mu = -𝔼[\beta^{\prime}Y _ {t}]$, making $𝔼[\beta^{\prime}Y _ {t-1} + \widetilde{\mu}] = 0$).

**Note.** The commentary on Part 4 names equation (16.19) the error-correction representation and $\alpha\beta' Y _ {t-1}$ the error-correction term. Section 16.17 Cointegration. Source passage: Ch_16/Ch_16.md, lines 990-1015; proof lines 1517-1624; manuscript p. 580.

**Note (references).** (1) Engle, Robert F. and Clive W. J. Granger (1987): “Co-integration and error correction: Representation, estimation and testing,” *Econometrica*, 55, 251-276. · [DOI 10.2307/1913236](https://doi.org/10.2307/1913236) (2) Johansen, Soren (1991): “Estimation and hypothesis testing of cointegration vectors in the presence of linear trend,” *Econometrica*, 59, 1551-1580. · [DOI 10.2307/2938278](https://doi.org/10.2307/2938278) (3) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/GrangerLevels.lean#L51-L393)
