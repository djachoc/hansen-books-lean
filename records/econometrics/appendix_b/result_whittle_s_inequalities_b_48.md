[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Whittle's Inequalities B.48)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Marcinkiewicz-Zygmund Inequality B.47), Result (Minkowski's Inequality B.34), Result (Khintchine's Inequality B.45), Result (Cauchy-Schwarz Inequality B.32)

**Regime.** mutually independent scalar random variables X_1, ..., X_n with E[X_i] = 0; exponent r >= 2; E&#124;X_i&#124;^r <= B\_{1r} < infty for (B.48) and E&#124;X_i&#124;^{2r} <= B\_{2r} < infty for (B.49); real weights a_i and real n x n matrix A

**Delivers.** L^r moment bounds for linear forms sum_i a_i X_i and centered quadratic forms X'AX - E[X'AX]

**Statement.**
**Whittle's Inequalities**. (Whittle, 1960) Assume $X _ {i} \in ℝ$ and for some $r \geq 2, 𝔼\left\vert X _ {i}\right\vert^{r} \leq B _ {1 r}\lt\infty$. There is a constant $C _ {1 r}\lt\infty$ such that for any mutually independent $X _ {i}$ with $𝔼\left[X _ {i}\right]=0$, and any real numbers $a _ {i}$,

$$
    𝔼\left\vert\sum _ {i=1}^{n} a _ {i} X _ {i}\right\vert^{r} \leq C _ {1 r}\left\vert\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right\vert^{r / 2} . \qquad (\text{B.48})
$$

Furthermore, if $𝔼\left\vert X _ {i}\right\vert^{2 r} \leq B _ {2 r}\lt\infty$ then there is a constant $C _ {2 r}\lt\infty$ such that for any real $n \times n$ matrix $𝑨$ and setting $X=\left(X _ {1}, \ldots, X _ {n}\right)^{\prime}$,

$$
    𝔼\left\vert X^{\prime} 𝑨 X-𝔼\left[X^{\prime} 𝑨 X\right]\right\vert^{r} \leq C _ {2 r} \mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨\right)^{r / 2} . \qquad (\text{B.49})
$$

Our proof shows that we can set $C _ {1 r}=M _ {r} B _ {1 r}$ and $C _ {2 r}=4^{r} K _ {r} C _ {1 r}^{1 / 2} B _ {2 r}^{1 / 2}$, where $M _ {r}$ and $K _ {r}$ are from the Marcinkiewicz-Zygmund and Khinchine inequalities.

**Referenced equations:**

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    𝔼\left\vert\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right\vert^{r} \leq K _ {r}\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{r / 2}, \qquad (\text{B.45})
$$

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq M _ {r} 𝔼\left\vert\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right\vert^{r / 2} \qquad (\text{B.47})
$$

$$
    \begin{aligned}
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} & =𝔼\left\vert 𝔼 _ {Y} \sum _ {i=1}^{n}\left(X _ {i}-Y _ {i}\right)\right\vert^{r} \cr
    & \leq 𝔼\left[𝔼 _ {Y}\left\vert\sum _ {i=1}^{n}\left(X _ {i}-Y _ {i}\right)\right\vert^{r}\right] \cr
    & =𝔼\left\vert\sum _ {i=1}^{n} Z _ {i}\right\vert^{r} \qquad (\text{B.63})
    \end{aligned}
$$

**Proof.**
**Proof of Whittle's Inequality (B.48)**. By the Marcinkiewicz-Zygmund inequality (B.47), Minkowski's inequality (B.34), and $𝔼\left\vert X _ {i}\right\vert^{r} \leq B _ {1 r}$

$$
    \begin{aligned}
    𝔼\left\vert\sum _ {i=1}^{n} a _ {i} X _ {i}\right\vert^{r} & \leq M _ {r} 𝔼\left\vert\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2} \mkern0mu X _ {i}^{2}\right\vert^{r / 2} \cr
    & \leq M _ {r}\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\left(𝔼\left\vert X _ {i}\right\vert^{r}\right)^{2 / r}\right)^{r / 2} \cr
    & \leq B _ {1 r} M _ {r}\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{r / 2} .
    \end{aligned}
$$

which is (B.48) with $C _ {1 r}=B _ {1 r} M _ {r}$ as claimed. ■

**Proof of Whittle's Inequality (B.49)**. As shown in (B.63)

$$
    𝔼\left\vert X^{\prime} 𝑨 X-𝔼\left[X^{\prime} 𝑨 X\right]\right\vert^{r} \leq 𝔼\left\vert X^{\prime} 𝑨 X-Y^{\prime} 𝑨 Y\right\vert^{r} \qquad (\text{B.77})
$$

where $Y=\left(Y _ {1}, \ldots, Y _ {n}\right)^{\prime}$ is an independent copy of $X$. We can write

$$
    (X+Y)^{\prime} 𝑨(X-Y)=\xi^{\prime}(X-Y)
$$

where $\xi=𝑨(X+Y)$.

Independence implies exchangeability which implies the distribution of $X _ {i}-Y _ {i}$ conditional on $X _ {i}+Y _ {i}$ is symmetric about the origin. To see this formally, by exchangeability

$$
    \begin{aligned}
    ℙ\left[X _ {i}-Y _ {i} \leq u \mid X _ {i}+Y _ {i}=v\right] & =ℙ\left[Y _ {i}-X _ {i} \leq u \mid Y _ {i}+X _ {i}=v\right] \cr
    & =1-ℙ\left[Y _ {i}-X _ {i}\gt u \mid Y _ {i}+X _ {i}=v\right] \cr
    & =1-ℙ\left[X _ {i}-Y _ {i}\lt-u \mid X _ {i}+Y _ {i}=v\right] \cr
    & =ℙ\left[X _ {i}-Y _ {i} \geq-u \mid X _ {i}+Y _ {i}=v\right]
    \end{aligned}
$$

which is the definition of a symmetric distribution. Thus we can write $X _ {i}-Y _ {i}=\eta _ {i} \varepsilon _ {i}$ where $\eta _ {i}=\left\vert X _ {i}-Y _ {i}\right\vert$ and $\varepsilon _ {i}$ is an independent Rademacher random variable.

Denote the $i^{t h}$ element of $\xi$ as $\xi _ {i}=𝒂 _ {i}^{\prime}(X+Y)$ where $𝒂 _ {i}^{\prime}$ is the $i^{t h}$ column of $𝑨$. Then $\xi^{\prime}(X-Y)=\sum _ {i=1}^{n} \xi _ {i} \eta _ {i} \varepsilon _ {i}$. Applying Khintchine's inequality (B.45)

$$
    \begin{aligned}
    𝔼\left\vert X^{\prime} 𝑨 X-Y^{\prime} 𝑨 Y\right\vert^{r} & =𝔼\left\vert\sum _ {i=1}^{n} \xi _ {i} \eta _ {i} \varepsilon _ {i}\right\vert^{r} \cr
    & \leq K _ {r} 𝔼\left[\left(\sum _ {i=1}^{n} \mkern0mu \xi _ {i}^{2} \mkern0mu \eta _ {i}^{2}\right)^{r / 2}\right] \cr
    & \leq K _ {r}\left(\sum _ {i=1}^{n}\left(𝔼\left[\left\vert\xi _ {i}\right\vert^{r}\left\vert\eta _ {i}\right\vert^{r}\right]\right)^{2 / r}\right)^{r / 2} \cr
    & \leq K _ {r}\left(\sum _ {i=1}^{n}\left(𝔼\left[\xi _ {i}^{2 r}\right]\right)^{1 / r}\left(𝔼\left[\eta _ {i}^{2 r}\right]\right)^{1 / r}\right)^{r / 2} . \qquad (\text{B.78})
    \end{aligned}
$$

The first inequality is Minkowski's (B.34), the second is Cauchy-Schwarz (B.32). Observe that

$$
    𝔼\left[\eta _ {i}^{2 r}\right] \leq 2^{2 r} 𝔼\left[X _ {i}^{2 r}\right] \leq 2^{2 r} B _ {2 r} .
$$

By Whittle's first inequality (B.48)

$$
    𝔼\left[\xi _ {i}^{2 r}\right]=𝔼\left\vert\sum _ {j=1}^{n} a _ {j i}\left(X _ {j}+Y _ {j}\right)\right\vert^{2 r} \leq 2^{2 r} C _ {1 r}\left(\sum _ {j=1}^{n} \mkern0mu a _ {j i}^{2}\right)^{r} .
$$

Hence (B.78) is bounded by

$$
    4^{r} K _ {r} C _ {1 r}^{1 / 2} B _ {2 r}^{1 / 2}\left(\sum _ {i=1}^{n} \mkern0mu \sum _ {j=1}^{n} \mkern0mu a _ {j i}^{2}\right)^{r / 2}=4^{r} K _ {r} C _ {1 r}^{1 / 2} B _ {2 r}^{1 / 2}\left(\mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨\right)^{r / 2}\right)^{r / 2} .
$$

This is (B.49) with $C _ {2 r}=4^{r} K _ {r} C _ {1 r}^{1 / 2} B _ {2 r}^{1 / 2}$.

**Note (printed slip).** In the proof of (B.49), the text sets $\xi = 𝑨(X+Y)$ in $(X+Y)^{\prime}𝑨(X-Y) = \xi^{\prime}(X-Y)$ and later calls $𝒂 _ i^{\prime}$ the $i^{t h}$ column of $𝑨$; read $\xi = 𝑨^{\prime}(X+Y)$ with $𝒂 _ i$ denoting the $i^{t h}$ column of $𝑨$ (matching $\xi _ i = \sum _ {j=1}^n a _ {ji}(X _ j + Y _ j)$ below), and note that $X^{\prime}𝑨X - Y^{\prime}𝑨Y = (X+Y)^{\prime}\tilde{𝑨}(X-Y)$ uses the symmetric part $\tilde{𝑨} = (𝑨 + 𝑨^{\prime})/2$ when $𝑨$ is asymmetric.

**Note (printed slip).** The final display in the proof of (B.49) duplicates the exponent $r/2$, printing $(\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨)^{r/2})^{r/2}$; read $(\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨))^{r/2}$.

**Note (addendum).** The stated formula $C _ {2r} = 4^r K _ r C _ {1r}^{1/2} B _ {2r}^{1/2}$ has the wrong scaling in $X$: rescaling $X \mapsto \sigma X$ multiplies the left-hand side of (B.49) by $\sigma^{2r}$, whereas $C _ {1r}^{1/2} B _ {2r}^{1/2} = (M _ r B _ {1r})^{1/2} B _ {2r}^{1/2}$ scales as $\sigma^{3r/2}$ and fails for large $\sigma$. In the proof of (B.49), applying (B.48) to the ${2}r$-th moment $𝔼[\xi _ i^{2r}]$ requires $C _ {1,2r} = M _ {2r} B _ {2r}$ rather than $C _ {1r}$, yielding $C _ {2r} = 4^r K _ r C _ {1,2r}^{1/2} B _ {2r}^{1/2} = 4^r K _ r M _ {2r}^{1/2} B _ {2r}$.

**Note (addendum).** Mathematical completion (hypotheses, $r \ge 2$ necessity, atom-free symmetrization in (B.49), and Hanson–Wright context): Complementing the printed slips and the addendum correcting $C _ {2r}$ to $4^{r}K _ {r}M _ {2r}^{1/2}B _ {2r}$ (cf. Whittle (1960, Theorem 2)): (1) *Hypotheses for both (B.48) and (B.49)*: $X _ {1}, \dots, X _ {n}$ must be *mutually independent* with $𝔼[X _ {i}] = 0$ in *both* (B.48) and (B.49). Dropping $𝔼[X _ {i}] = 0$ in (B.49) falsifies the bound as $n$ grows: for $X _ {i} = 1 + Z _ {i}$ with $Z _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $r = 2$, and $𝑨 = n^{-1}𝟏 _ {n}𝟏 _ {n}^{\prime}$, $\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = 1$ yet $X^{\prime}𝑨𝑿 - 𝔼[X^{\prime}𝑨𝑿] = 2\sum _ {i=1}^{n} Z _ {i} + (n^{-1}(\sum _ {i=1}^{n} Z _ {i})^{2} - 1)$ has second moment $4n + 2 \to \infty$ (in the proof, step $𝔼[\xi _ {i}^{2r}] \le 2^{2r}C _ {1,2r}(\sum _ {j=1}^{n} a _ {ji}^{2})^{r}$ applies (B.48) to $X _ {j} + Y _ {j}$, requiring $𝔼[X _ {j} + Y _ {j}] = 0$). (2) *Sharpness of* $r \ge 2$: the proof of (B.48) applies `Result (Minkowski's Inequality B.34)` in $L^{r/2}$ to $\sum _ {i=1}^{n} a _ {i}^{2}X _ {i}^{2}$, which requires $r/2 \ge 1 \iff r \ge 2$; for $1 \le r \lt 2$, taking $a _ {i} = n^{-1/2}$ and independent symmetric $X _ {i}$ with $ℙ[X _ {i} = \pm n^{1/r}] = (2n)^{-1}$ and $ℙ[X _ {i} = 0] = 1 - n^{-1}$ gives $𝔼\vert X _ {i}\vert^{r} = 1$ and $(\sum _ {i=1}^{n} a _ {i}^{2})^{r/2} = 1$, yet on the event where exactly one $X _ {i} \ne 0$ (probability $(1 - n^{-1})^{n-1} \to e^{-1}$) we have $\vert\sum _ {i=1}^{n} a _ {i}X _ {i}\vert^{r} = n^{1 - r/2} \to \infty$. (3) *Rigorous conditional Rademacher symmetrization in (B.49)*: the printed proof conditions on the zero-probability event $\lbrace X _ {i} + Y _ {i} = v\rbrace$ and ignores atoms $\lbrace X _ {i} = Y _ {i}\rbrace$ when defining $\varepsilon _ {i}$ via $X _ {i} - Y _ {i} = \vert X _ {i} - Y _ {i}\vert\varepsilon _ {i}$. Instead, set $\tilde{𝑨} := (𝑨 + 𝑨^{\prime})/2$ so $X^{\prime}𝑨𝑿 - Y^{\prime}𝑨𝒀 = X^{\prime}\tilde{𝑨}X - Y^{\prime}\tilde{𝑨}Y = (X + Y)^{\prime}\tilde{𝑨}(X - Y) = \tilde{\boldsymbol{\xi}}^{\prime}(X - Y)$ where $\tilde{\boldsymbol{\xi}} := \tilde{𝑨}(X + Y)$ depends *only* on $X + Y$, and introduce i.i.d. Rademacher variables $\tilde{\varepsilon} _ {1}, \dots, \tilde{\varepsilon} _ {n}$ independent of $(X, Y)$ on an enlarged space; because $(X _ {i}, Y _ {i}) _ {i=1}^{n}$ are mutually independent exchangeable pairs ($(X _ {i}, Y _ {i}) \stackrel{d}{=} (Y _ {i}, X _ {i}){}$), $((X _ {i} + Y _ {i}, X _ {i} - Y _ {i})) _ {i=1}^{n} \stackrel{d}{=} ((X _ {i} + Y _ {i}, \tilde{\varepsilon} _ {i}(X _ {i} - Y _ {i}))) _ {i=1}^{n}$ holds for *all* distributions (discrete or continuous), so $\tilde{\boldsymbol{\xi}}^{\prime}(X - Y) \stackrel{d}{=} \sum _ {i=1}^{n} \tilde{\xi} _ {i}(X _ {i} - Y _ {i})\tilde{\varepsilon} _ {i}$ with $(\tilde{\varepsilon} _ {1}, \dots, \tilde{\varepsilon} _ {n}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (\tilde{\boldsymbol{\xi}}, X - Y)$. Conditioning on $(X, Y)$ and applying `Result (Khintchine's Inequality B.45)` then rigorously yields (B.78) with $\tilde{𝑨}$, and `Result (Schwarz Inequality B.12)` gives $\mathop{\mathrm{tr}}\nolimits(\tilde{𝑨}^{\prime}\tilde{𝑨}) = \frac{1}{2}\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) + \frac{1}{2}\mathop{\mathrm{tr}}\nolimits(𝑨^{2}) \le \mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨)$ (see also Boucheron, Lugosi, and Massart (2013, Example 2.12) for sub-Gaussian Hanson–Wright tail bounds).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 320-332; proof lines 900-910, 912-968; manuscript p. 984.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Whittle, Peter (1960): “Bounds for the moments of linear and quadratic forms in independent variables,” *Theory of Probability and Its Applications*, 5, 302-305. · [DOI 10.1137/1105028](https://doi.org/10.1137/1105028)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4128-L4149). Proved: both inequalities, with constants built from the Khintchine constant, which is larger than the book's when r lies strictly between 2 and 3. Not proved: the book's constants for those r.
