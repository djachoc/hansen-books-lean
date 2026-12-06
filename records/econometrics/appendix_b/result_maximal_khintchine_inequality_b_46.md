[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Maximal Khintchine Inequality B.46)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Jensen's Inequality B.27), Result (Exponential Inequality B.43)

**Regime.** independent Rademacher random variables varepsilon_1, ..., varepsilon_n; J >= 2; real numbers a\_{ji}

**Delivers.** maximal Rademacher expectation bound of order (log J)^{1/2} max\_{1 <= j <= J} (sum\_{i=1}^n a\_{ji}^2)^{1/2}

**Statement.**
**Maximal Khintchine Inequality**. If $\varepsilon _ {i}$ are independent Rademacher random variables and $J \geq 2$, then for any real numbers $a _ {j i}$,

$$
    𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right\vert\right] \leq 2(\log J)^{1 / 2} \max _ {1 \leq j \leq J}\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{1 / 2} . \qquad (\text{B.46})
$$

**Referenced equations:**

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

$$
    𝔼\left[\exp \left(\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right)\right] \leq \exp \left(\frac{\sum _ {i=1}^{n} a _ {i}^{2}}{2}\right) . \qquad (\text{B.43})
$$

**Proof.**
**Proof of Maximal Khintchine Inequality (B.46)**. Set

$$
    C=\max _ {1 \leq j \leq J}\left(\frac{\sum _ {i=1}^{n} a _ {j i}^{2}}{2 \log (2 J)}\right)^{1 / 2} . \qquad (\text{B.74})
$$

Since $\exp (x)$ is convex, by Jensen's inequality (B.27),

$$
    \begin{aligned}
    \exp \left(𝔼\left[\frac{1}{C} \max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right\vert\right]\right) & \leq 𝔼\left[\exp \left(\frac{1}{C} \max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right\vert\right)\right] \cr
    & =𝔼\left[\max _ {1 \leq j \leq J} \exp \left(\frac{1}{C}\left\vert\sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right\vert\right)\right] \cr
    & \leq J \max _ {1 \leq j \leq J} 𝔼\left[\exp \left(\frac{1}{C}\left\vert\sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right\vert\right)\right] . \qquad (\text{B.75})
    \end{aligned}
$$

The second inequality uses $𝔼\left[\max _ {1 \leq j \leq J}\left\vert Z _ {j}\right\vert\right] \leq \sum _ {j=1}^{J} 𝔼\left\vert Z _ {j}\right\vert \leq J \max _ {1 \leq j \leq J} 𝔼\left\vert Z _ {j}\right\vert$.

For a random variable $Y$ symmetrically distributed about zero,

$$
    \begin{aligned}
    𝔼[\exp (\vert Y\vert)] & =𝔼[\exp (Y) \mathbb{1}\lbrace Y\gt0\rbrace]+𝔼[\exp (-Y) \mathbb{1}\lbrace Y\lt0\rbrace] \cr
    & =2 𝔼[\exp (Y) \mathbb{1}\lbrace Y\gt0\rbrace] \cr
    & \leq 2 𝔼[\exp (Y)] .
    \end{aligned}
$$

Thus (B.75) is bounded by

$$
    2 J \max _ {1 \leq j \leq J} 𝔼\left[\exp \left(\frac{1}{C} \sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right)\right] \leq 2 J \max _ {1 \leq j \leq J} \exp \left(\frac{1}{2 C^{2}} \sum _ {i=1}^{n} \mkern0mu a _ {j i}^{2}\right)=(2 J)^{2} .
$$

The inequality is the Exponential Inequality (B.43). The equality substitutes (B.74) for $C$.

We have shown

$$
    \exp \left(𝔼\left[\frac{1}{C} \max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right\vert\right]\right) \leq(2 J)^{2} .
$$

Taking logs, multiplying by $C$, and substituting (B.74) we obtain

$$
    𝔼\left[\max _ {1 \leq j \leq J}\left\vert\sum _ {i=1}^{n} a _ {j i} \varepsilon _ {i}\right\vert\right] \leq(2 \log (2 J))^{1 / 2} \max _ {1 \leq j \leq J}\left(\sum _ {i=1}^{n} \mkern0mu a _ {j i}^{2}\right)^{1 / 2} .
$$

Using $2 \leq J$ to make the simplification $(2 \log (2 J))^{1 / 2} \leq 2(\log (J))^{1 / 2}$ we obtain (B.46).

**Note (printed slip).** Display (B.46) prints $a _ i^2$ in place of $a _ {j i}^2$ on the right-hand side; read $\max _ {1 \leq j \leq J}(\sum _ {i=1}^n a _ {ji}^2)^{1/2}$, as established at the end of the proof.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $J \ge 2$, real numbers $a _ {ji} \in ℝ$ ($1 \le j \le J, 1 \le i \le n$), and mutually independent Rademacher random variables $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ (reading $a _ {j i}^{2}$ on the right-hand side of (B.46), as noted in the printed slip). Two details in the printed proof require care: (i) setting $C := \max _ {1 \le j \le J}(\sum _ {i=1}^{n} a _ {ji}^{2})^{1/2}$, dividing by $C$ in (B.74)–(B.75) requires $C \gt 0$—if $C = 0$, then $a _ {j i} = 0$ for all $j, i$, so both sides of (B.46) equal ${0}$ directly; (ii) in bounding $𝔼[\exp(\vert Y\vert)]$ for symmetric $Y := \frac{1}{C}\sum _ {i=1}^{n} a _ {ji}\varepsilon _ {i}$, the printed decomposition $𝔼[e^{Y}\mathbb{1}\lbrace Y \gt 0\rbrace] + 𝔼[e^{-Y}\mathbb{1}\lbrace Y \lt 0\rbrace]$ omits the point mass $\lbrace Y = 0\rbrace$, which has *positive* probability for Rademacher sums (e.g., $n = 2, a _ {j1} = a _ {j2} = 1$ gives $ℙ[Y = 0] = 1/2$)! Instead, use the everywhere inequality $e^{\vert y\vert} \le e^{y} + e^{-y}$ for all $y \in ℝ$ (including $y = 0$, where ${1 \le 2}$): by symmetry $-Y \stackrel{d}{=} Y$, $𝔼[\exp(\vert Y\vert)] \le 𝔼[\exp(Y)] + 𝔼[\exp(-Y)] = 2𝔼[\exp(Y)]$, recovering (B.75) without omission. Note also that optimizing ${\lambda \gt 0}$ via $\exp(\lambda 𝔼[\max _ {j}\vert S _ {j}\vert]) \le \sum _ {j=1}^{J} 𝔼[e^{\lambda S _ {j}} + e^{-\lambda S _ {j}}] \le 2J\exp(\lambda^{2}C^{2}/2)$ at $\lambda = (2\log(2J))^{1/2}/C$ yields the sharper constant $(2\log(2J))^{1/2} \le 2(\log J)^{1/2}$ for all $J \ge 2$ since $\log 2 \le \log J$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.5)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 306-310; proof lines 836-884; manuscript p. 984.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L2787-L2932)
