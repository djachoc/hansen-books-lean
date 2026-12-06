[Econometrics: records](../README.md) / [`appendix_b`](../appendix_b.md) / part 5 of 5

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

---

### Result (Rosenthal's Inequality B.50)

**Depends on:** Result (Lyapunov's Inequality B.35), Result (Marcinkiewicz-Zygmund Inequality B.47), Result (Loève's cr Inequality B.5), Result (Jensen's Inequality B.27), Result (Hölder's Inequality B.31), Result (Hölder's Inequality B.11), Result (Geometric Mean Inequality B.4)

**Regime.** independent scalar random variables X_1, ..., X_n with E[X_i] = 0; exponent r > 0

**Delivers.** Rosenthal moment bound E&#124;sum\_{i=1}^n X_i&#124;^r <= R_r { (sum\_{i=1}^n E[X_i^2])^{r/2} + sum\_{i=1}^n E&#124;X_i&#124;^r }

**Statement.**
**Rosenthal's Inequality**. For any $r\gt0$ there is a constant $R _ {r}\lt\infty$ such that if $X _ {i} \in ℝ$ are independent and $𝔼\left[X _ {i}\right]=0$,

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq R _ {r}\left\lbrace\left(\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right]\right)^{r / 2}+\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r}\right\rbrace . \qquad (\text{B.50})
$$

Our proof establishes that (B.50) holds with $R _ {r}=2^{r(r-2) / 8} M _ {r}$ where $M _ {r}$ is from the Marcinkiewicz-Zygmund inequality.

**Referenced equations:**

$$
    x _ {1}^{a _ {1}} x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}} \leq \sum _ {j=1}^{m} a _ {j} x _ {j} . \qquad (\text{B.4})
$$

$$
    \vert a+b\vert^{r} \leq C _ {r}\left(\vert a\vert^{r}+\vert b\vert^{r}\right) \qquad (\text{B.7})
$$

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q} . \qquad (\text{B.11})
$$

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}\left(𝔼\Vert Y\Vert^{q}\right)^{1 / q} . \qquad (\text{B.31})
$$

$$
    \left(𝔼\Vert X\Vert^{r}\right)^{1 / r} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p} . \qquad (\text{B.35})
$$

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq M _ {r} 𝔼\left\vert\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right\vert^{r / 2} \qquad (\text{B.47})
$$

**Proof.**
**Proof of Rosenthal's Inequality (B.50)**. Define $\mu _ {s}=\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{s}$ for any $s\gt0$.

Take $0\lt r \leq 2$. By Lyapunov's inequality (B.35)

$$
    \left(𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r}\right)^{1 / r} \leq\left(𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{2}\right)^{1 / 2}=\mu _ {2}^{1 / 2} .
$$

Raising to the power $r$ implies (B.50). For the remainder assume $r\gt2$.

By the Marcinkiewicz-Zygmund inequality (B.47)

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq M _ {r} 𝔼\left\vert S _ {n}\right\vert^{r / 2} \qquad (\text{B.79})
$$

where $S _ {n}=\sum _ {i=1}^{n} X _ {i}^{2}$. For any $i$, using the $c _ {r}$ inequality (B.7)

$$
    \left\vert S _ {n}\right\vert^{r / 2-1}=\left\vert X _ {i}+\sum _ {j \neq i} X _ {j}\right\vert^{r / 2-1} \leq c _ {r / 2-1}\left(\left\vert X _ {i}\right\vert^{r / 2}+\left\vert\sum _ {j \neq i} X _ {j}\right\vert^{r / 2-1}\right) .
$$

Thus

$$
    \begin{aligned}
    𝔼\left\vert S _ {n}\right\vert^{r / 2} & =𝔼\left[S _ {n}\left\vert S _ {n}\right\vert^{r / 2-1}\right] \cr
    & =\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\left\vert S _ {n}\right\vert^{r-2}\right] \cr
    & \leq c _ {r / 2-1} \sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\left(\left\vert X _ {i}\right\vert^{r / 2}+\left\vert\sum _ {j \neq i} X _ {j}\right\vert^{r / 2-1}\right)\right] \cr
    & \leq c _ {r / 2-1}\left(\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r}+\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\left\vert\sum _ {j \neq i} X _ {j}^{2}\right\vert^{r / 2-1}\right]\right) \cr
    & =c _ {r / 2-1}\left(\mu _ {r}+\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right] 𝔼\left\vert\sum _ {j \neq i} X _ {j}^{2}\right\vert^{r / 2-1}\right) \cr
    & \leq c _ {r / 2-1}\left(\mu _ {r}+\mu _ {2} 𝔼\left\vert S _ {n}\right\vert^{r / 2-1}\right) . \qquad (\text{B.80})
    \end{aligned}
$$

The second-to-last line holds because $X _ {i}^{2}$ is independent of $\sum _ {j \neq i} X _ {j}^{2}$. The final inequality holds because $\sum _ {j \neq i} X _ {j}^{2} \leq S _ {n}$ and $\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right]=\mu _ {2}$.

Suppose $2 \leq r \leq 4$. Then $r / 2-1 \leq 1$. By Jensen's inequality (B.27), $𝔼\left\vert S _ {n}\right\vert^{r / 2-1} \leq\left(𝔼\left\vert S _ {n}\right\vert\right)^{r / 2-1}=\mu _ {2}^{r / 2-1}$. Also, $c _ {r / 2-1}=1$. Together, we can bound (B.80) by $\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r}+\mu _ {2}^{r / 2}$. This implies

$$
    𝔼\left\vert S _ {n}\right\vert^{r / 2} \leq \sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r}+\mu _ {2}^{r / 2} . \qquad (\text{B.81})
$$

We now establish

$$
    𝔼\left\vert S _ {n}\right\vert^{s / 2} \leq 2^{s(s-2) / 8}\left(\mu _ {s}+\mu _ {2}^{s / 2}\right) \qquad (\text{B.82})
$$

for all $s \geq 2$ by a recursive argument. (B.81) shows that (B.82) holds for $2 \leq s \leq 4$. We now show that (B.82) for $s=r-2$ implies (B.82) for $s=r$. Take $r\gt4$. Using (B.80), $c _ {r / 2-1}=2^{r / 2-2}$ and (B.82)

$$
    \begin{aligned}
    𝔼\left\vert S _ {n}\right\vert^{r / 2} & \leq 2^{r / 2-2}\left(\mu _ {r}+\mu _ {2} 𝔼\left\vert S _ {n}\right\vert^{r / 2-1}\right) \cr
    & \leq 2^{r / 2-2}\left(\mu _ {r}+\mu _ {2} 2^{(r-2)(r-4) / 8}\left(\mu _ {r-2}+\mu _ {2}^{(r-2) / 2}\right)\right) \cr
    & \leq 2^{r / 2-2} 2^{(r-2)(r-4) / 8}\left(\mu _ {r}+\mu _ {2} \mu _ {r-2}+\mu _ {2}^{r / 2}\right) \cr
    & =2^{r(r-2) / 8-1}\left(\mu _ {r}+\mu _ {2} \mu _ {r-2}+\mu _ {2}^{r / 2}\right) .
    \end{aligned}
$$

Using Hölder's inequality (B.31), Hölder's inequality for vectors (B.11), and the geometric mean inequality (B.4)

$$
    \begin{aligned}
    \mu _ {2} \mu _ {r-2} & \leq \mu _ {2} \sum _ {i=1}^{n}\left(𝔼\left[X _ {i}^{2}\right]\right)^{2 /(r-2)}\left(𝔼\left\vert X _ {i}\right\vert^{r}\right)^{(r-4) /(r-2)} \cr
    & \leq \mu _ {2}\left(\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right]\right)^{2 /(r-2)}\left(\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r}\right)^{(r-4) /(r-2)} \cr
    & =\mu _ {2}^{r /(r-2)} \mu _ {r}^{(r-4) /(r-2)} \cr
    & \leq \frac{2}{r-2} \mu _ {2}^{r / 2}+\frac{r-4}{r-2} \mu _ {r} \cr
    & \leq \mu _ {2}^{r / 2}+\mu _ {r} .
    \end{aligned}
$$

Together,

$$
    𝔼\left\vert S _ {n}\right\vert^{r / 2} \leq 2^{r(r-2) / 8}\left(\mu _ {r}+\mu _ {2}^{r / 2}\right)
$$

which is (B.82) for $s=r$. This shows that (B.82) holds for all $s \geq 2$.

(B.79) and (B.82) imply (B.50) for $r\gt2$.

**Note (printed slip).** In the proof, the unnumbered expansion of $\vert S _ n\vert^{r/2-1}$ writes $\vert X _ i + \sum _ {j \neq i} X _ j\vert^{r/2-1}$ for $\vert X _ i^2 + \sum _ {j \neq i} X _ j^2\vert^{r/2-1}$ and bounds it by $c _ {r/2-1}(\vert X _ i\vert^{r/2} + \vert\sum _ {j \neq i} X _ j\vert^{r/2-1})$ instead of $C _ {r/2-1}(\vert X _ i\vert^{r-2} + \vert\sum _ {j \neq i} X _ j^2\vert^{r/2-1})$ (using lowercase $c _ {r/2-1}$ for $C _ {r/2-1}$ of (B.7)); in display (B.80), the second line prints exponent $r-2$ in place of $r/2-1$ on $\vert S _ n\vert$, and the third line carries over $\vert X _ i\vert^{r/2}$ and $\vert\sum _ {j \neq i} X _ j\vert^{r/2-1}$ in place of $\vert X _ i\vert^{r-2}$ and $\vert\sum _ {j \neq i} X _ j^2\vert^{r/2-1}$ before simplifying to $\vert X _ i\vert^r$ and $\vert\sum _ {j \neq i} X _ j^2\vert^{r/2-1}$ in the fourth line.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $r \gt 0$, and mutually independent Borel-measurable real random variables $X _ {1}, \dots, X _ {n}$ with $𝔼\vert X _ {i}\vert \lt \infty$, $𝔼[X _ {i}] = 0$, and $𝔼\vert X _ {i}\vert^{r} \lt \infty$ for all $i = 1, \dots, n$ (when $0 \lt r \le 2$ and $\mu _ {2} := \sum _ {i=1}^{n} 𝔼[X _ {i}^{2}] = \infty$, (B.50) holds trivially with $+\infty$ on the right, whereas `Result (Bahr-Esseen Inequality B.42)` yields the finite bound $2\mu _ {r}$ without second moments; when $\mu _ {2} \lt \infty$ and $0 \lt r \le 2$, `Result (Lyapunov's Inequality B.35)` gives $𝔼\vert\sum _ {i=1}^{n} X _ {i}\vert^{r} \le \mu _ {2}^{r/2}$ with constant $1 \lt 2^{r(r+6)/8} = 2^{r(r-2)/8}M _ {r}$, where $M _ {r} := 2^{r}K _ {r}$ extends `Result (Marcinkiewicz-Zygmund Inequality B.47)` algebraically to $0 \lt r \lt 1$). For $r \gt 2$, $𝔼\vert X _ {i}\vert^{r} \lt \infty$ guarantees $𝔼[S _ {n}^{r/2}] \le n^{r/2-1}\mu _ {r} \lt \infty$ ($S _ {n} = \sum _ {i=1}^{n} X _ {i}^{2}$) and $\mu _ {s} \lt \infty$ for all $0 \lt s \le r$ before recursion, and in the $r \gt 4$ interpolation step $\vert X _ {i}\vert^{r-2} = \vert X _ {i}\vert^{\frac{4}{r-2}}\vert X _ {i}\vert^{\frac{r(r-4)}{r-2}}$, `Result (Hölder's Inequality B.31)` and `Result (Hölder's Inequality B.11)` apply with conjugate exponents $p = \frac{r-2}{2} \gt 1$ and $q = \frac{r-2}{r-4} \gt 1$ ($\frac{1}{p} + \frac{1}{q} = 1$), followed by `Result (Geometric Mean Inequality B.4)` on $(\mu _ {2}^{r/2})^{\frac{2}{r-2}}\mu _ {r}^{\frac{r-4}{r-2}} \le \frac{2}{r-2}\mu _ {2}^{r/2} + \frac{r-4}{r-2}\mu _ {r}$. For a martingale difference sequence $(X _ {i}, ℱ _ {i}) _ {i=1}^{n}$ with $2 \le r \lt \infty$, Burkholder's / Rosenthal's martingale inequality (Hall and Heyde (1980, Theorem 2.12)) replaces $\mu _ {2}^{r/2}$ by $𝔼[(\sum _ {i=1}^{n} 𝔼[X _ {i}^{2} \mid ℱ _ {i-1}])^{r/2}]$.

**Note.** For a generalization of Rosenthal's inequality to the matrix case, the text refers to B. E. Hansen (2015). Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 334-340; proof lines 970-1050; manuscript p. 984.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Hansen, Bruce E. (2015): “The integrated mean squared error of series regression and a Rosenthal Hilbert-space inequality,” *Econometric Theory*, 31, 337-361. · [DOI 10.1017/s0266466614000322](https://doi.org/10.1017/s0266466614000322)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4153-L4693)

---

### Result (Kolmogorov's Inequality B.51)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 7.13

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; E[X_i^2] < infty; threshold epsilon > 0

**Delivers.** maximal partial-sum tail bound P[max\_{1 <= j <= n} &#124;sum\_{i=1}^j X_i&#124; > epsilon] <= epsilon^{-2} sum\_{i=1}^n E[X_i^2]

**Statement.**
**Kolmogorov's Inequality**. If $X _ {i}$ are independent, $𝔼\left[X _ {i}\right]=0$, and $𝔼\left[X _ {i}^{2}\right]\lt\infty$, then for any ${\epsilon\gt0}$

$$
    ℙ\left[\max _ {1 \leq j \leq n}\left\vert\sum _ {i=1}^{j} X _ {i}\right\vert\gt\epsilon\right] \leq \epsilon^{-2} \sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right] . \qquad (\text{B.51})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 7.13."

**Note (addendum).** Mathematical completion (omitted proof of Kolmogorov's maximal inequality): Assume $n \ge 1$, ${\epsilon \gt 0}$, and $X _ {1}, \dots, X _ {n}$ are *mutually* independent Borel-measurable real random variables with $𝔼[X _ {i}^{2}] \lt \infty$ (hence $𝔼\vert X _ {i}\vert \lt \infty$) and $𝔼[X _ {i}] = 0$, and set $S _ {0} := 0$ and $S _ {j} := \sum _ {i=1}^{j} X _ {i}$ ($1 \le j \le n$; cf. `hansen_2022_probabilitystatistics :: Theorem 7.13`, Hall and Heyde (1980, Theorem 2.1), and Davidson (1994, Theorem 15.14)). Neither mean zero nor mutual independence can be dropped: for the independent but uncentred constants $X _ {1} = X _ {2} \equiv 1$ and $\epsilon = 3/2$, $ℙ[\max _ {j \le 2}\vert S _ {j}\vert \gt 3/2] = 1 \gt 8/9 = \epsilon^{-2}(1 + 1)$, and the centred but dependent choice $X _ {1} = X _ {2} := \eta$ for a single Rademacher variable $\eta$ gives the same numbers, since $\vert S _ {2}\vert = 2 \gt 3/2$ surely. *Proof*: Partition the maximal event $A := \lbrace\max _ {1 \le j \le n} \vert S _ {j}\vert \gt \epsilon\rbrace$ by first passage time $\tau := \min\lbrace j \in \lbrace1, \dots, n\rbrace : \vert S _ {j}\vert \gt \epsilon\rbrace$ into pairwise disjoint measurable events $A _ {j} := \lbrace\vert S _ {j}\vert \gt \epsilon\rbrace \cap \bigcap _ {k=1}^{j-1} \lbrace\vert S _ {k}\vert \le \epsilon\rbrace \in \sigma(X _ {1}, \dots, X _ {j})$ ($1 \le j \le n$), so $A = \bigsqcup _ {j=1}^{n} A _ {j}$. For each $j = 1, \dots, n$, write $S _ {n} = S _ {j} + (S _ {n} - S _ {j})$ ($S _ {n} - S _ {n} := 0$); expanding $S _ {n}^{2}\mathbb{1} _ {A _ {j}}$ gives $𝔼[S _ {n}^{2}\mathbb{1} _ {A _ {j}}] = 𝔼[S _ {j}^{2}\mathbb{1} _ {A _ {j}}] + 2𝔼[S _ {j}\mathbb{1} _ {A _ {j}}(S _ {n} - S _ {j})] + 𝔼[(S _ {n} - S _ {j})^{2}\mathbb{1} _ {A _ {j}}]$. Because $S _ {j}\mathbb{1} _ {A _ {j}}$ is $\sigma(X _ {1}, \dots, X _ {j})$-measurable and $S _ {n} - S _ {j} = \sum _ {i=j+1}^{n} X _ {i}$ is $\sigma(X _ {j+1}, \dots, X _ {n})$-measurable, mutual independence (`hansen_2022_probabilitystatistics :: Theorem 4.5`) and $𝔼\vert S _ {j}\mathbb{1} _ {A _ {j}}\vert \le 𝔼\vert S _ {j}\vert \lt \infty$ yield $𝔼[S _ {j}\mathbb{1} _ {A _ {j}}(S _ {n} - S _ {j})] = 𝔼[S _ {j}\mathbb{1} _ {A _ {j}}]𝔼[S _ {n} - S _ {j}] = 0$. Since $(S _ {n} - S _ {j})^{2}\mathbb{1} _ {A _ {j}} \ge 0$ and $S _ {j}^{2} \gt \epsilon^{2}$ on $A _ {j}$, we obtain $𝔼[S _ {n}^{2}\mathbb{1} _ {A _ {j}}] \ge 𝔼[S _ {j}^{2}\mathbb{1} _ {A _ {j}}] \ge \epsilon^{2}ℙ[A _ {j}]$. Summing over $j = 1, \dots, n$ and using $\sum _ {j=1}^{n} \mathbb{1} _ {A _ {j}} = \mathbb{1} _ {A} \le 1$ plus orthogonality $𝔼[X _ {i}X _ {k}] = 0$ ($i \ne k$) gives $\epsilon^{2}ℙ[A] = \sum _ {j=1}^{n} \epsilon^{2}ℙ[A _ {j}] \le \sum _ {j=1}^{n} 𝔼[S _ {n}^{2}\mathbb{1} _ {A _ {j}}] = 𝔼[S _ {n}^{2}\mathbb{1} _ {A}] \le 𝔼[S _ {n}^{2}] = \sum _ {i=1}^{n} 𝔼[X _ {i}^{2}]$, dividing by $\epsilon^{2} \gt 0$ to establish (B.51). More generally, Doob's submartingale maximal inequality (Hall and Heyde (1980, Theorem 2.1); Davidson (1994, Theorem 15.14)) yields $\epsilon^{p}ℙ[\max _ {1 \le j \le n} \vert S _ {j}\vert \gt \epsilon] \le 𝔼\vert S _ {n}\vert^{p}$ for any martingale $(S _ {j}, ℱ _ {j}) _ {j=1}^{n}$ and $p \ge 1$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 344-348; manuscript p. 985.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4697-L4711). Also: [`result_kolmogorov_s_inequality_b_indep_extend`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4713-L4779), [`result_kolmogorov_s_inequality_b_fin`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L4781-L4842)

---

### Result (Billingsley's Inequality B.52)

**Depends on:** Result (Chebyshev's Inequality B.38)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; partial sums S_i = sum\_{j=1}^i X_j; sigma_n^2 = var[S_n]; threshold lambda > 2 sqrt(2)

**Delivers.** Lévy-Ottaviani-Billingsley maximal tail inequality P[max\_{1 <= i <= n} &#124;S_i&#124; > sigma_n lambda] <= 2 P[&#124;S_n&#124; > sigma_n lambda / 2]

**Statement.**
**Billingsley's Inequality**. If $X _ {i}$ are independent, $𝔼\left[X _ {i}\right]=0, S _ {i}=\sum _ {j=1}^{i} X _ {j}$, and $\sigma _ {n}^{2}=\mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]$, then for any $\lambda\gt2 \sqrt{2}$,

$$
    ℙ\left[\max _ {1 \leq i \leq n}\left\vert S _ {i}\right\vert\gt\sigma _ {n} \lambda\right] \leq 2 ℙ\left[\left\vert S _ {n}\right\vert\gt\frac{\sigma _ {n} \lambda}{2}\right] . \qquad (\text{B.52})
$$

Billingsley (1968, Lemma 10.7).

**Referenced equations:**

$$
    ℙ[\vert X-𝔼[X]\vert\gt\epsilon] \leq \epsilon^{-2} \mathop{\mathrm{var}}\nolimits[X] . \qquad (\text{B.38})
$$

**Proof.**
**Proof of Billingsley's Inequality (B.52)**. Without loss of generality assume $\sigma _ {n}^{2}=1$. Define the events

$$
    A _ {i}=\left\lbrace\left\vert S _ {i}\right\vert\gt\lambda, \max _ {j\lt i}\left\vert S _ {j}\right\vert \leq \lambda\right\rbrace .
$$

These events are disjoint. Their union is

$$
    A=\bigcup _ {i=1}^{n} A _ {i}=\left\lbrace\max _ {i \leq n}\left\vert S _ {i}\right\vert\gt\lambda\right\rbrace .
$$

Then

$$
    ℙ[A]=ℙ\left[\bigcup _ {i=1}^{n} A _ {i}\right] \leq ℙ\left[\left\vert S _ {n}\right\vert\gt\frac{\lambda}{2}\right]+ℙ\left[\left\lbrace\bigcup _ {i=1}^{n} A _ {i}\right\rbrace \cap\left\lbrace\left\vert S _ {n}\right\vert \leq \frac{\lambda}{2}\right\rbrace\right] .
$$

Since the $A _ {i}$ are disjoint the second term on the right equals

$$
    \sum _ {i=1}^{n} ℙ\left[A _ {i} \cap\left\lbrace\left\vert S _ {n}\right\vert \leq \frac{\lambda}{2}\right\rbrace\right] \leq \sum _ {i=1}^{n} ℙ\left[A _ {i} \cap\left\lbrace\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right\rbrace\right],
$$

the inequality because the events $\left\lbrace\left\vert S _ {i}\right\vert\gt\lambda\right\rbrace$ and $\left\lbrace\left\vert S _ {n}\right\vert \leq \frac{\lambda}{2}\right\rbrace$ imply $\left\lbrace\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right\rbrace$. The events $A _ {i}$ and $\left\lbrace\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right\rbrace$ independent (because $X _ {i}$ are independent) so final term equals

$$
    \sum _ {i=1}^{n} ℙ\left[A _ {i}\right] ℙ\left[\left\vert S _ {n}-S _ {i}\right\vert\gt\frac{\lambda}{2}\right] \leq \sum _ {i=1}^{n} ℙ\left[A _ {i}\right] \frac{4}{\lambda^{2}} \mathop{\mathrm{var}}\nolimits\left[S _ {n}-S _ {i}\right] \leq \sum _ {i=1}^{n} ℙ\left[A _ {i}\right] \frac{4}{\lambda^{2}} \leq \frac{ℙ[A]}{2} .
$$

The first inequality is Chebyshev's, the second is $\mathop{\mathrm{var}}\nolimits\left[S _ {n}-S _ {i}\right] \leq \sigma _ {n}^{2}=1$, the final is $4 / \lambda^{2}\lt1 / 2$ when $\lambda \gt 2 \sqrt{2}$. We have shown that $ℙ[A] \leq ℙ\left[\left\vert S _ {n}\right\vert\gt\lambda / 2\right]+ℙ[A] / 2$, which upon rearrangement is (B.52).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $\lambda \gt 2\sqrt{2}$, and $X _ {1}, \dots, X _ {n}$ are *mutually* independent Borel-measurable real random variables with $𝔼[X _ {i}^{2}] \lt \infty$ and $𝔼[X _ {i}] = 0$ for all $i = 1, \dots, n$ (so $\sigma _ {n}^{2} = \sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[X _ {i}] = 𝔼[S _ {n}^{2}] \lt \infty$; cf. Billingsley (1995, Theorem 22.5) and Etemadi's moment-free counterpart $ℙ[\max _ {i \le n}\vert S _ {i}\vert \ge 3\alpha] \le 3\max _ {i \le n}ℙ[\vert S _ {i}\vert \ge \alpha]$ in Billingsley (1999, Theorem M19)). In the printed proof, normalizing to $\sigma _ {n}^{2} = 1$ via $X _ {i}/\sigma _ {n}$ requires $\sigma _ {n} \gt 0$: if $\sigma _ {n} = 0$, then $\mathop{\mathrm{var}}\nolimits[X _ {i}] = 0$ and $𝔼[X _ {i}] = 0$ imply $X _ {i} = 0$ $ℙ$-a.s. for every $i$, so $S _ {i} = 0$ $ℙ$-a.s. and for $\lambda \gt 2\sqrt{2} \gt 0$ both sides of (B.52) read $ℙ[0 \gt 0] = 0$, holding trivially. When $\sigma _ {n} = 1$: on $A _ {i} \cap \lbrace\vert S _ {n}\vert \le \lambda/2\rbrace$ we have $\vert S _ {i}\vert \gt \lambda$ and $\vert S _ {n}\vert \le \lambda/2$, so the reverse triangle inequality gives $\vert S _ {n} - S _ {i}\vert \ge \vert S _ {i}\vert - \vert S _ {n}\vert \gt \lambda - \lambda/2 = \lambda/2$; mutual independence ensures $A _ {i} \in \sigma(X _ {1}, \dots, X _ {i}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \sigma(X _ {i+1}, \dots, X _ {n}) \ni \lbrace\vert S _ {n} - S _ {i}\vert \gt \lambda/2\rbrace$ (trivial at $i = n$ where $ℙ[\vert0\vert \gt \lambda/2] = 0$); and rearranging $ℙ[A] \le ℙ[\vert S _ {n}\vert \gt \lambda/2] + (4/\lambda^{2})ℙ[A]$ actually holds for all ${\lambda \gt 2}$ with factor $(1 - 4/\lambda^{2})^{-1}$, which is ${\lt 2}$ when $\lambda \gt 2\sqrt{2}$ ($4/\lambda^{2} \lt 1/2$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 350-356; proof lines 1054-1084; manuscript p. 985.

**Note (references).** (1) Billingsley, Patrick (1968): *Convergence of Probability Measures*, Wiley. · [ISBN 0-471-07242-7](https://openlibrary.org/books/OL5615634M) (2) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (3) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L5165-L5211). Also: [`result_billingsley_s_inequality_b_fin`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L5213-L5286)

---

[Previous part](part_04.md) · End of [`appendix_b`](../appendix_b.md)
