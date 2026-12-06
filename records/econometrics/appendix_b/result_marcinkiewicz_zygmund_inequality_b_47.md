[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Marcinkiewicz-Zygmund Inequality B.47)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Symmetrization Inequality B.44), Result (Khintchine's Inequality B.45)

**Regime.** independent scalar random variables X_1, ..., X_n with E[X_i] = 0; exponent r >= 1

**Delivers.** moment bound E&#124;sum\_{i=1}^n X_i&#124;^r <= M_r E&#124;sum\_{i=1}^n X_i^2&#124;^{r/2} with M_r = 2^r K_r

**Statement.**
**Marcinkiewicz-Zygmund Inequality**. If $X _ {i} \in ℝ$ are independent and $𝔼\left[X _ {i}\right]=0$, then for any $r \geq 1$,

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq M _ {r} 𝔼\left\vert\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right\vert^{r / 2} \qquad (\text{B.47})
$$

where $M _ {r}=2^{r} K _ {r}$ with $K _ {r}$ from the Khintchine inequality.

**Referenced equations:**

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq 2^{r} 𝔼\left\vert\sum _ {i=1}^{n} X _ {i} \varepsilon _ {i}\right\vert^{r} . \qquad (\text{B.44})
$$

$$
    𝔼\left\vert\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right\vert^{r} \leq K _ {r}\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{r / 2}, \qquad (\text{B.45})
$$

**Proof.**
**Proof of Marcinkiewicz-Zygmund Inequality (B.47)**. Let $\varepsilon _ {i}$ be independent Rademacher random variables. Let $𝔼 _ {X}$ and $𝔼 _ {\varepsilon}$ denote expectations conditional on $X _ {i}$ and $\varepsilon _ {i}$, respectively. By the symmetrization inequality (B.44)

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq 2^{r} 𝔼\left\vert\sum _ {i=1}^{n} \varepsilon _ {i} X _ {i}\right\vert^{r}=2^{r} 𝔼 _ {\varepsilon}\left[𝔼 _ {X}\left\vert\sum _ {i=1}^{n} \varepsilon _ {i} X _ {i}\right\vert^{r}\right] . \qquad (\text{B.76})
$$

The expectation $𝔼 _ {X}$ treats $X _ {i}$ as fixed, so we can apply Khintchine's inequality (B.45). Thus (B.76) is bounded by

$$
    2^{r} K _ {r} 𝔼 _ {\varepsilon}\left(\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right)^{r / 2}=2^{r} K _ {r} 𝔼\left(\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right)^{r / 2} .
$$

This is (B.47).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $r \ge 1$, and mutually independent Borel-measurable real random variables $X _ {1}, \dots, X _ {n}$ with $𝔼\vert X _ {i}\vert \lt \infty$ and $𝔼[X _ {i}] = 0$ (in $[0, \infty]$, if $𝔼(\sum _ {i=1}^{n} X _ {i}^{2})^{r/2} = \infty$ then (B.47) is trivial, while $𝔼(\sum _ {i=1}^{n} X _ {i}^{2})^{r/2} \lt \infty$ is equivalent to $𝔼\vert X _ {i}\vert^{r} \lt \infty$ for all $i$ since $\max _ {i}\vert X _ {i}\vert^{r} \le (\sum _ {i=1}^{n} X _ {i}^{2})^{r/2} \le n^{\max(0, r/2-1)}\sum _ {i=1}^{n} \vert X _ {i}\vert^{r}$ by `Result (Loève's cr Inequality B.5)`). In the printed proof, construct mutually independent Rademacher random variables $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ on a product probability space *jointly independent of* $(X _ {1}, \dots, X _ {n})$ so `Result (Symmetrization Inequality B.44)` applies, and note a notational swap in (B.76): $𝔼 _ {X}$ is defined as expectation conditional on $(X _ {1}, \dots, X _ {n})$ (integrating over $\boldsymbol{\varepsilon}$ with $𝑿$ held fixed), so Tonelli's theorem writes $2^{r}𝔼\vert\sum _ {i=1}^{n} X _ {i}\varepsilon _ {i}\vert^{r} = 2^{r}𝔼[𝔼[\thinspace\vert\sum _ {i=1}^{n} X _ {i}\varepsilon _ {i}\vert^{r} \mid X _ {1}, \dots, X _ {n}]] \le 2^{r}K _ {r}𝔼[(\sum _ {i=1}^{n} X _ {i}^{2})^{r/2}]$ (the outer expectation is over $𝑿$, not $𝔼 _ {\varepsilon}$). For $1 \lt r \lt \infty$, Burkholder's inequality (Hall and Heyde (1980, Theorem 2.10)) extends (B.47) to a two-sided equivalence $c _ {r}𝔼(\sum _ {i=1}^{n} X _ {i}^{2})^{r/2} \le 𝔼\vert\sum _ {i=1}^{n} X _ {i}\vert^{r} \le C _ {r}𝔼(\sum _ {i=1}^{n} X _ {i}^{2})^{r/2}$ for arbitrary martingale difference sequences $(X _ {i}, ℱ _ {i}) _ {i=1}^{n}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 312-318; proof lines 886-898; manuscript p. 984.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L3134-L3298). Proved: the inequality, with the constant built as in the book from the Khintchine constant, which is larger than the book's when r lies strictly between 2 and 3. Not proved: the book's constant for those r.
