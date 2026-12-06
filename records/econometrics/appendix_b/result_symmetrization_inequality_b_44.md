[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Symmetrization Inequality B.44)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Jensen's Inequality B.27), Result (Loève's cr Inequality B.5)

**Regime.** independent scalar random variables X_1, ..., X_n with E[X_i] = 0; independent Rademacher random variables varepsilon_1, ..., varepsilon_n (mutually independent of X); exponent r >= 1

**Delivers.** symmetrization moment bound E&#124;sum\_{i=1}^n X_i&#124;^r <= 2^r E&#124;sum\_{i=1}^n X_i varepsilon_i&#124;^r

**Statement.**
**Symmetrization Inequality**. If $X _ {i} \in ℝ$ are independent, $𝔼\left[X _ {i}\right]=0$, and $\varepsilon _ {i}$ are independent Rademacher random variables, then for any $r \geq 1$,

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq 2^{r} 𝔼\left\vert\sum _ {i=1}^{n} X _ {i} \varepsilon _ {i}\right\vert^{r} . \qquad (\text{B.44})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (\text{B.6})
$$

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

**Proof.**
**Proof of Symmetrization Inequality (B.44)**. Let $Y _ {j i}$ be an independent copy of $X _ {j i}$ (a random variable independent of $X _ {j i}$ with the same distribution). Let $𝔼 _ {X}$ denote expectation conditional on $X _ {j i}$. Since $𝔼 _ {X}\left[Y _ {j i}\right]=0$,

$$
    𝔼 _ {X}\left[\sum _ {i=1}^{n}\left(X _ {j i}-Y _ {j i}\right)\right]=\sum _ {i=1}^{n} X _ {j i} . \qquad (\text{B.69})
$$

Using (B.69) and Jensen's inequality (B.27) (because $\vert u\vert^{r}$ is convex for $r \geq 1$ )

$$
    \max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert^{r}=\max _ {1 \leq j \leq J}\left\vert 𝔼 _ {X}\left[\sum _ {i=1}^{n}\left(X _ {j i}-Y _ {j i}\right)\right]\right\vert^{r} \leq \max _ {1 \leq j \leq J} 𝔼 _ {X}\left\vert\sum _ {i=1}^{n}\left(X _ {j i}-Y _ {j i}\right)\right\vert^{r} \leq 𝔼 _ {X} \max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n}\left(X _ {j i}-Y _ {j i}\right)\right\vert^{r} .
$$

Taking unconditional expectations we obtain

$$
    𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} X _ {j i}\right\vert^{r}\right] \leq 𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n}\left(X _ {j i}-Y _ {j i}\right)\right\vert^{r}\right] . \qquad (\text{B.70})
$$

The random variables $X _ {j i}-Y _ {j i}$ are symmetrically distributed about 0, and therefore have the same distribution as $\left(X _ {j i}-Y _ {j i}\right) \varepsilon _ {i}$. Making this substitution and applying the $c _ {r}$ inequality (B.6), (B.70) equals

$$
    \begin{aligned}
    𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n}\left(X _ {j i}-Y _ {j i}\right) \varepsilon _ {i}\right\vert^{r}\right] & \leq 2^{r-1}\left(𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} X _ {j i} \varepsilon _ {i}\right\vert^{r}\right]+𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} Y _ {j i} \varepsilon _ {i}\right\vert^{r}\right]\right) \cr
    & =2^{r} 𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} X _ {j i} \varepsilon _ {i}\right\vert^{r}\right],
    \end{aligned}
$$

where the final equality holds because the two sums are identically distributed. This is (B.44).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $r \ge 1$, $X _ {1}, \dots, X _ {n}$ are mutually independent real random variables with $𝔼\vert X _ {i}\vert \lt \infty$ and $𝔼[X _ {i}] = 0$ (and $𝔼\vert X _ {i}\vert^{r} \lt \infty$, else the right side is $+\infty$ or both sides are infinite), and $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ are mutually independent Rademacher random variables that are *jointly independent of* $(X _ {1}, \dots, X _ {n})$ (van der Vaart and Wellner (1996, Lemma 2.3.1); Boucheron, Lugosi, and Massart (2013, Lemma 11.4)). Joint independence $(\varepsilon _ {1}, \dots, \varepsilon _ {n}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (X _ {1}, \dots, X _ {n})$ is omitted in the statement and proof but is indispensable: if $\varepsilon _ {1}, \varepsilon _ {2}$ are independent Rademachers and we set $X _ {1} := \varepsilon _ {1}, X _ {2} := -\varepsilon _ {2}$, then $X _ {1}, X _ {2}$ are independent centered Rademachers with $𝔼\vert X _ {1} + X _ {2}\vert^{2} = 2$, whereas $X _ {1}\varepsilon _ {1} + X _ {2}\varepsilon _ {2} = 1 - 1 = 0$ identically so the right-hand side of (B.44) is ${0 \lt 2}$! In the printed proof of the maximal extension ($1 \le j \le J$), the random *vectors* $𝑿 _ {i} := (X _ {1i}, \dots, X _ {Ji})^{\prime} \in ℝ^{J}$ must be mutually independent across $i = 1, \dots, n$ (with $(\varepsilon _ {1}, \dots, \varepsilon _ {n}) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} (𝑿 _ {1}, \dots, 𝑿 _ {n}){}$): letting $(𝒀 _ {1}, \dots, 𝒀 _ {n})$ be an independent copy of $(𝑿 _ {1}, \dots, 𝑿 _ {n})$ independent of $\boldsymbol{\varepsilon}$, each pair $(𝑿 _ {i}, 𝒀 _ {i})$ is exchangeable so $𝑫 _ {i} := 𝑿 _ {i} - 𝒀 _ {i}$ satisfies $-𝑫 _ {i} \stackrel{d}{=} 𝑫 _ {i}$ independently across $i = 1, \dots, n$, whence $(𝑫 _ {1}, \dots, 𝑫 _ {n}) \stackrel{d}{=} (e _ {1}𝑫 _ {1}, \dots, e _ {n}𝑫 _ {n})$ for every deterministic sign vector $(e _ {1}, \dots, e _ {n}) \in \lbrace-1, +1\rbrace^{n}$ and therefore $(𝑫 _ {1}, \dots, 𝑫 _ {n}) \stackrel{d}{=} (\varepsilon _ {1}𝑫 _ {1}, \dots, \varepsilon _ {n}𝑫 _ {n})$ unconditionally. Note also the reverse desymmetrization bound $𝔼\vert\sum _ {i=1}^{n} X _ {i}\varepsilon _ {i}\vert^{r} \le 2^{r}𝔼\vert\sum _ {i=1}^{n} X _ {i}\vert^{r}$ when $𝔼[X _ {i}] = 0$ (by conditioning on $\boldsymbol{\varepsilon}$ and subtracting $\sum _ {i=1}^{n} \varepsilon _ {i}𝔼[Y _ {i}] = 0$).

**Note.** The proof establishes the maximal generalization over $1 \leq j \leq J$, which specializes to (B.44) when $J = 1$. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 292-296; proof lines 739-766; manuscript p. 984.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1239-L1510)
