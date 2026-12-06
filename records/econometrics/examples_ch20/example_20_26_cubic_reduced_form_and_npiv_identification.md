[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (20.26 cubic reduced form and NPIV identification)

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator)

**Statement.**
For example, suppose we use a polynomial basis with $K=L=3$. Then the reduced form system (ignoring intercepts) is

$$
    \left[\begin{array}{c}
    X \cr
    X^{2} \cr
    X^{3}
    \end{array}\right]=\left[\begin{array}{lll}
    \Gamma _ {11} & \Gamma _ {21} & \Gamma _ {31} \cr
    \Gamma _ {12} & \Gamma _ {22} & \Gamma _ {32} \cr
    \Gamma _ {13} & \Gamma _ {13} & \Gamma _ {23}
    \end{array}\right]\left[\begin{array}{c}
    Z \cr
    Z^{2} \cr
    Z^{3}
    \end{array}\right]+\left[\begin{array}{l}
    u _ {1} \cr
    u _ {2} \cr
    u _ {3}
    \end{array}\right] . \qquad (20.36)
$$

This is modeling the conditional mean of $X, X^{2}$, and $X^{3}$ as linear functions of $Z, Z^{2}$, and $Z^{3}$.

To understand if the coefficient $\beta _ {K}$ is identified it is useful to consider the simple reduced form equation $X=\gamma _ {0}+\gamma _ {1} Z+u$. Assume that $\gamma _ {1} \neq 0$ so that the equation is strongly identified and assume for simplicity that $u$ is independent of $Z$ with mean zero and variance $\sigma _ {u}^{2}$. The identification properties of the
reduced form are invariant to rescaling and recentering $X$ and $Z$ so without loss of generality we can set $\gamma _ {0}=0$ and $\gamma _ {1}=1$. Then we can calculate that the coefficient matrix in (20.36) is

$$
    \left[\begin{array}{lll}
    \Gamma _ {11} & \Gamma _ {21} & \Gamma _ {31} \cr
    \Gamma _ {12} & \Gamma _ {22} & \Gamma _ {32} \cr
    \Gamma _ {13} & \Gamma _ {13} & \Gamma _ {23}
    \end{array}\right]=\left[\begin{array}{ccc}
    1 & 0 & 0 \cr
    0 & 1 & 0 \cr
    3 \sigma _ {u}^{2} & 0 & 1
    \end{array}\right] .
$$

Notice that this is lower triangular and full rank. It turns out that this property holds for any values of $K=L$ so the coefficient matrix in (20.36) is full rank for any choice of $K=L$. This means that identification of the coefficient $\beta _ {K}$ is strong if the reduced form equation for $X$ is strong. Thus to check the identification condition for $\beta _ {K}$ it is sufficient to check the reduced form equation for $X$. A critically important caveat, however, as discussed in the following section, is that identification of $\beta _ {K}$ does not mean that the structural function $m(x)$ is identified.

**Note (printed slip).** In both (20.36) and the evaluated ${3 \times 3}$ matrix below it, the third row of $\Gamma _ K^{\prime}$ prints $(\Gamma _ {13}, \Gamma _ {13}, \Gamma _ {23})$; read $(\Gamma _ {13}, \Gamma _ {23}, \Gamma _ {33})$.

**Note (addendum).** Mathematical completion: Under $X = Z + u$ with $u$ independent of $Z$, $𝔼[u] = 0$, $𝔼[u^{2}] = \sigma _ {u}^{2}$, and $𝔼[u^{3}] = \mu _ {3}$, exact conditional moments are $𝔼[X \mid Z] = Z$, $𝔼[X^{2} \mid Z] = \sigma _ {u}^{2} + Z^{2}$, and $𝔼[X^{3} \mid Z] = \mu _ {3} + 3\sigma _ {u}^{2}Z + Z^{3}$. Because $\sigma _ {u}^{2} \gt 0$ (whenever $X$ has endogenous noise) and possibly $\mu _ {3} \ne 0$, $𝔼[X^{2} \mid Z]$ and $𝔼[X^{3} \mid Z]$ are *not* linear combinations of $(Z, Z^{2}, Z^{3})$ without a constant! Rather, the displayed ${3 \times 3}$ matrix $\bigl(\substack{1\cr 0\cr 3\sigma _ {u}^{2}}\mkern4mu \substack{0\cr 1\cr 0}\mkern4mu \substack{0\cr 0\cr 1}\bigr)$ is the exact ${3 \times 3}$ **slope submatrix** (equivalently the Frisch-Waugh-Lovell demeaned reduced-form matrix after projecting out ${1}$) when an intercept ${1}$ is included in *both* $X _ {K} = (1, X, X^{2}, X^{3})^{\prime}$ and $Z _ {L} = (1, Z, Z^{2}, Z^{3})^{\prime}$ ($K = L = 4$), where $𝔼[X _ {4} \mid Z] = \boldsymbol{\Pi} _ {4}^{\prime}Z _ {4}$ has the exact ${4 \times 4}$ lower-triangular matrix $\boldsymbol{\Pi} _ {4}^{\prime} = \bigl(\substack{1\cr 0\cr \sigma _ {u}^{2}\cr \mu _ {3}}\mkern4mu \substack{0\cr 1\cr 0\cr 3\sigma _ {u}^{2}}\mkern4mu \substack{0\cr 0\cr 1\cr 0}\mkern4mu \substack{0\cr 0\cr 0\cr 1}\bigr)$. More generally, for any polynomial order $p \ge 1$ ($K = L = p + 1$ including ${1}$) under $X = \gamma _ {0} + \gamma _ {1}Z + u$ with $\gamma _ {1} \ne 0$, $u \perp Z$, $𝔼\vert u\vert^{p} \lt \infty$, and $\vert\mathop{\mathrm{supp}}\nolimits(P _ {Z})\vert \ge p + 1$ with $𝔼[Z^{2p}] \lt \infty$ (so $𝑸 _ {ZL} = 𝔼[Z _ {L}Z _ {L}^{\prime}] \gt 0$), binomial expansion gives $𝔼[X^{j} \mid Z] = \sum _ {m=0}^{j}\binom{j}{m}(\gamma _ {0} + \gamma _ {1}Z)^{m}𝔼[u^{j-m}] = \sum _ {\ell=0}^{j}\Pi _ {\ell+1,j+1}Z^{\ell}$ with $\Pi _ {\ell+1,j+1} = 0$ for $\ell \gt j$ and diagonal entries $\Pi _ {j+1,j+1} = \gamma _ {1}^{j}$ ($j = 0, \dots, p$); hence $\boldsymbol{\Pi} _ {p+1}^{\prime}$ is lower triangular with determinant $\prod _ {j=0}^{p}\gamma _ {1}^{j} = \gamma _ {1}^{p(p+1)/2} \ne 0$ (`Theorem A.1`), proving $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {L}X _ {K}^{\prime}]) = \mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZL}\boldsymbol{\Pi} _ {p+1}) = p + 1 = K$ for every $p \ge 1$ (even when $u \sim U[-1, 1]$ fails nonparametric completeness in `Example (20.27 uniform reduced form failing completeness)`, because no nonzero polynomial lies in the periodic kernel $\ker(T)$!).

**Note.** Works out the polynomial reduced-form matrix for $K = L = 3$ under the linear reduced form $X = Z + u$ with $u$ independent of $Z$, showing that $\Gamma _ K^{\prime}$ is lower triangular with unit diagonal and hence full rank for any $K = L$, while cautioning that identification of $\beta _ K$ does not imply identification of $m(x)$. Section 20.26 Nonparametric Instrumental Variables Regression. Source passage: Ch_20/Ch_20.md, lines 895-934; manuscript p. 731-732.
