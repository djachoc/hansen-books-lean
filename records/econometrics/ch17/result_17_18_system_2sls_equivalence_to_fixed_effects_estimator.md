[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.18 system 2SLS equivalence to fixed effects estimator)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Regime.** deterministic sample algebra for balanced panel system of T within-transformed equations with instrument matrix (17.53)

**Delivers.** exact algebraic equality between system 2SLS (GMM with 2SLS weight matrix) and the fixed effects estimator

**Statement.**
Take the fixed effects model after applying the within transformation (17.21). We can view this as a system of $T$ equations, one for each time period $t$. This is a multivariate regression model. Using the notation of Chapter 11 define the $T \times k T$ regressor matrix

$$
    \overline{𝑿} _ {i}=\left(\begin{array}{cccc}
    \dot{X} _ {i 1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \dot{X} _ {i 2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \dot{X} _ {i T}^{\prime}
    \end{array}\right) . \qquad (17.53)
$$

If we treat each time period as a separate equation we have the $k T$ moment conditions

$$
    𝔼\left[\overline{𝑿} _ {i}^{\prime}\left(\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \beta\right)\right]=0 .
$$

This is an overidentified system of equations when $T \geq 3$ as there are $k$ coefficients and $k T$ moments. (However, the moments are collinear due to the within transformation. There are $k(T-1)$ effective moments.) Interpreting this model in the context of multivariate regression, overidentification is achieved by the restriction that the coefficient vector $\beta$ is constant across time periods.

This shows that if we treat each time period as a separate equation with its separate moment equation so that the system is over-identified, and then estimate by GMM using the 2SLS weight matrix, the resulting GMM estimator equals the simple fixed effects estimator. There is no change by adding the additional moment conditions.

**Referenced equations:**

$$
    \dot{Y} _ {i t}=\dot{X} _ {i t}^{\prime} \beta+\dot{\varepsilon} _ {i t} \qquad (17.21)
$$

**Proof.**
This model can be interpreted as a regression of $\dot{𝒀} _ {i}$ on $\dot{𝑿} _ {i}$ using the instruments $\overline{𝑿} _ {i}$. The 2SLS estimator using matrix notation is

$$
    \widehat{\beta}=\left(\left(\dot{𝑿}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \dot{𝑿}\right)\right)^{-1}\left(\left(\dot{𝑿}^{\prime} \overline{𝑿}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} \dot{𝒀}\right)\right) .
$$

Notice that

$$
    \begin{aligned}
    & \overline{𝑿}^{\prime} \overline{𝑿}=\sum _ {i=1}^{n}\left(\begin{array}{cccc}
    \dot{X} _ {i 1} & 0 & \cdots & 0 \cr
    \vdots & \dot{X} _ {i 2} & & \vdots \cr
    0 & 0 & \cdots & \dot{X} _ {i T}
    \end{array}\right)\left(\begin{array}{cccc}
    \dot{X} _ {i 1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \dot{X} _ {i 2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \dot{X} _ {i T}^{\prime}
    \end{array}\right) \cr
    &=\left(\begin{array}{cccc}
    \sum _ {i=1}^{n} \dot{X} _ {i 1} \dot{X} _ {i 1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \sum _ {i=1}^{n} \dot{X} _ {i 2} \dot{X} _ {i 2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \sum _ {i=1}^{n} \dot{X} _ {i T} \dot{X} _ {i T}^{\prime}
    \end{array}\right), \cr
    & \overline{𝑿}^{\prime} \dot{𝑿}=\left(\begin{array}{c}
    \sum _ {i=1}^{n} \dot{X} _ {i 1} \dot{X} _ {i 1}^{\prime} \cr
    \vdots \cr
    \sum _ {i=1}^{n} \dot{X} _ {i T} \dot{X} _ {i T}^{\prime}
    \end{array}\right),
    \end{aligned}
$$

and

$$
    \overline{𝑿}^{\prime} \dot{𝒀}=\left(\begin{array}{c}
    \sum _ {i=1}^{n} \dot{X} _ {i 1} \dot{Y} _ {i 1} \cr
    \vdots \cr
    \sum _ {i=1}^{n} \dot{X} _ {i T} \dot{Y} _ {i T}
    \end{array}\right) .
$$

Thus the 2SLS estimator simplifies to

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\right)^{-1} \cr
    & \times\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{Y} _ {i t}\right)\right) \cr
    & =\left(\sum _ {t=1}^{T} \mkern0mu \sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{T} \mkern0mu \sum _ {i=1}^{n} \dot{X} _ {i t} \dot{Y} _ {i t}\right) \cr
    & =\widehat{\beta} _ {\mathrm{fe}}
    \end{aligned}
$$

the fixed effects estimator!

**Note (printed slip).** In the proof's displays for $\overline{𝑿}^{\prime} \overline{𝑿}$, $\overline{𝑿}^{\prime} \dot{𝑿}$, $\overline{𝑿}^{\prime} \dot{𝒀}$, and $\widehat{\beta} _ {2\mathrm{sls}}$, every sum over individuals $i$ prints upper limit $n$ instead of $N$.

**Note (addendum).** Mathematical completion (exact rank conditions and resolution of $T = 2$ singular inverse): Reading upper summation limit $N$ in place of printed $n$ throughout the proof, examine the block-diagonal instrument Gram matrix $\overline{𝑿}^{\prime}\overline{𝑿} = \mathop{\mathrm{diag}}\nolimits(\widehat{𝑺} _ {1}, \dots, \widehat{𝑺} _ {T})$ where $\widehat{𝑺} _ {t} := \sum _ {i=1}^{N}\dot{X} _ {it}\dot{X} _ {it}^{\prime} \in ℝ^{k \times k}$. For $T \ge 2$, although $\sum _ {t=1}^{T}\dot{X} _ {it} = 𝟎$ makes the *rows* of $\dot{𝑿} _ {i}$ sum to zero (and for $T = 2$, $\dot{X} _ {i1} = -\dot{X} _ {i2}$ gives $\widehat{𝑺} _ {1} = \widehat{𝑺} _ {2}$), each $k \times k$ block $\widehat{𝑺} _ {t}$ is invertible w.p.a. 1 whenever $𝔼[\dot{X} _ {it}\dot{X} _ {it}^{\prime}] \gt 𝟎$ for every $t = 1, \dots, T$ (requiring $N \ge k$ in sample; note that $\widehat{𝑺} _ {t} = 𝟎$ can still occur at a specific period $t$, e.g. at $t = 2$ when $T = 3$ and $X _ {i2} = \frac{1}{2}(X _ {i1} + X _ {i3})$ identically so $\dot{X} _ {i2} \equiv 𝟎$). Whenever $\widehat{𝑺} _ {t}$ is singular for some $t$, replacing $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$ by the Moore–Penrose pseudoinverse $(\overline{𝑿}^{\prime}\overline{𝑿})^{+} = \mathop{\mathrm{diag}}\nolimits(\widehat{𝑺} _ {1}^{+}, \dots, \widehat{𝑺} _ {T}^{+})$ still satisfies $\widehat{𝑺} _ {t}\widehat{𝑺} _ {t}^{+}\widehat{𝑺} _ {t} = \widehat{𝑺} _ {t}$ and $\widehat{𝑺} _ {t}\widehat{𝑺} _ {t}^{+}\sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it} = \sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it}$ (since $\sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it} \in \mathop{\mathrm{col}}\nolimits(\widehat{𝑺} _ {t})$ as $\widehat{𝑺} _ {t} = \dot{𝑿} _ {(t)}^{\prime}\dot{𝑿} _ {(t)}$ implies $\mathop{\mathrm{col}}\nolimits(\dot{𝑿} _ {(t)}^{\prime}) = \mathop{\mathrm{col}}\nolimits(\widehat{𝑺} _ {t})$!), so the 2SLS projection identity $\widehat{\beta} _ {2\mathrm{sls}} = (\sum _ {t=1}^{T}\widehat{𝑺} _ {t})^{-1}(\sum _ {t=1}^{T}\sum _ {i=1}^{N}\dot{X} _ {it}\dot{Y} _ {it}) = \widehat{\beta} _ {\mathrm{fe}}$ holds *unconditionally* whenever $\sum _ {t=1}^{T}\widehat{𝑺} _ {t} = \dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$! Note also that for $T = 2$, $\dot{X} _ {i1}\dot{\varepsilon} _ {i1} = (-\frac{1}{2}\Delta X _ {i2})(-\frac{1}{2}\Delta\varepsilon _ {i2}) = \dot{X} _ {i2}\dot{\varepsilon} _ {i2}$ makes the two $k$-blocks of $\overline{𝑿} _ {i}^{\prime}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\beta)$ identically equal (leaving $k(T - 1) = k$ effective moments), whereas for $T \ge 3$ the $k T$ moments are generally linearly independent (for $k = 1$, $\sum _ {t} c _ {t}\dot{X} _ {it}\dot{\varepsilon} _ {it} = 𝑿 _ {i}^{\prime}𝑴 _ {T}\mathop{\mathrm{diag}}\nolimits(c)𝑴 _ {T}\boldsymbol{\varepsilon} _ {i}$ vanishes identically only if $c = 𝟎$, so the book's count of $k(T - 1)$ effective moments is right only at $T = 2$) while $\dot{\boldsymbol{\varepsilon}} _ {i} = 𝑴 _ {T}\boldsymbol{\varepsilon} _ {i}$ has singular covariance $\sigma _ {\varepsilon}^{2}𝑴 _ {T}$ under spherical errors.

**Note.** Derived in the intervening paragraphs by evaluating the block-diagonal instrument cross-products and simplifying the 2SLS formula. Section 17.18 GMM Interpretation of Fixed Effects. Source passage: Ch_17/Ch_17.md, lines 945-961, 1018-1018; proof lines 963-1016; manuscript p. 621-622.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/SystemIV.lean#L11-L47)
