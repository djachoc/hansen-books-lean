[Econometrics: records](../README.md) / [`appendix_b`](../appendix_b.md) / part 4 of 5

### Definition (B.4 Rademacher random variable)

**Depends on:** none

**Statement.**
Some of the following inequalities make use of **Rademacher** random variables $\varepsilon$ which are two-point discrete variables satisfying

$$
    \begin{aligned}
    ℙ[\varepsilon=1] & =\frac{1}{2} \cr
    ℙ[\varepsilon=-1] & =\frac{1}{2} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formally, a Rademacher random variable is a Borel-measurable map $\varepsilon : (\Omega, ℱ, ℙ) \to ℝ$ with pushforward law $ℙ \circ \varepsilon^{-1} = \frac{1}{2}\delta _ {-1} + \frac{1}{2}\delta _ {+1}$. Consequently, $\vert\varepsilon\vert = 1$ and $\varepsilon^{2} = 1$ on $\lbrace\varepsilon \in \lbrace-1, 1\rbrace\rbrace$ ($ℙ$-a.s.), $\varepsilon$ is symmetric ($-\varepsilon \stackrel{d}{=} \varepsilon$), all odd moments vanish ($𝔼[\varepsilon^{2k+1}] = 0$), all even moments equal ${1}$ ($𝔼[\varepsilon^{2k}] = 1$), and its cumulant generating function satisfies $\log 𝔼[e^{a\varepsilon}] = \log \cosh(a) \le a^{2}/2$ for all $a \in ℝ$, making $\varepsilon$ sub-Gaussian with optimal variance proxy ${1}$ (Boucheron, Lugosi, and Massart (2013, Lemma 2.2)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 277-284; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001)

---

### Result (Exponential Inequality B.43)

**Depends on:** Definition (B.4 Rademacher random variable)

**Regime.** independent Rademacher random variables varepsilon_1, ..., varepsilon_n; arbitrary real constants a_1, ..., a_n

**Delivers.** sub-Gaussian moment generating function bound E[exp(sum\_{i=1}^n a_i varepsilon_i)] <= exp((sum\_{i=1}^n a_i^2) / 2)

**Statement.**
**Exponential Inequality**. If $\varepsilon _ {i}$ are independent Rademacher random variables, then for any constants $a _ {i}$,

$$
    𝔼\left[\exp \left(\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right)\right] \leq \exp \left(\frac{\sum _ {i=1}^{n} a _ {i}^{2}}{2}\right) . \qquad (\text{B.43})
$$

**Proof.**
**Proof of Exponential Inequality (B.43)**. Using the definition of the exponential function and the fact $(2 k)!\geq 2^{k} k!$,

$$
    \begin{aligned}
    \frac{\exp (-u)+\exp (u)}{2} & =\frac{1}{2} \sum _ {k=0}^{\infty} \frac{1}{k!}\left((-u)^{k}+u^{k}\right) \cr
    & =\sum _ {k=0}^{\infty} \frac{u^{2 k}}{(2 k)!} \cr
    & \leq \sum _ {k=0}^{\infty} \frac{\left(u^{2} / 2\right)^{k}}{k!} \cr
    & =\exp \left(\frac{u^{2}}{2}\right) . \qquad (\text{B.66})
    \end{aligned}
$$

Taking expectations and applying (B.66),

$$
    \exp \left(a _ {i} \varepsilon _ {i}\right)=\frac{\exp \left(-a _ {i}\right)+\exp \left(-a _ {i}\right)}{2} \leq \exp \left(\frac{\lambda^{2} a _ {i}^{2}}{2}\right) . \qquad (\text{B.67})
$$

Since the $\varepsilon _ {i}$ are independent and applying (B.67),

$$
    𝔼\left[\exp \left(\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right)\right]=\prod _ {i=1}^{n} 𝔼\left[\exp \left(a _ {i} \varepsilon _ {i}\right)\right] \leq \prod _ {i=1}^{n} \exp \left(\frac{\lambda^{2} a _ {i}^{2}}{2}\right)=\exp \left(\frac{\lambda^{2} \sum _ {i=1}^{n} a _ {i}^{2}}{2}\right) . \qquad (\text{B.68})
$$

This is (B.43).

**Note (printed slip).** Display (B.67) omits $𝔼[\cdot]$ on the left-hand side, prints $\exp(-a _ i) + \exp(-a _ i)$ for $\exp(-a _ i) + \exp(a _ i)$ in the numerator, and inserts an extraneous factor $\lambda^2$ on the right-hand side (carried into (B.68)); read $𝔼[\exp(a _ i\varepsilon _ i)] = (\exp(-a _ i) + \exp(a _ i))/2 \leq \exp(a _ i^2/2)$ and omit $\lambda^2$ in (B.68).

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, real constants $a _ {1}, \dots, a _ {n} \in ℝ$, and *mutually* independent Rademacher random variables $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ (complementing the printed slips in (B.67)–(B.68)). In the proof of $\cosh(a) = \sum _ {k=0}^{\infty} \frac{a^{2k}}{(2k)!} \le \sum _ {k=0}^{\infty} \frac{(a^{2}/2)^{k}}{k!} = \exp(a^{2}/2)$, the factorial inequality $(2k)! \ge 2^{k}k!$ holds for every integer $k \ge 0$ (equality at $k = 0, 1$) because $(2k)! = \prod _ {j=1}^{k} (2j)(2j - 1) = 2^{k}k!\prod _ {j=1}^{k} (2j - 1) \ge 2^{k}k!$, and mutual independence of $(\varepsilon _ {1}, \dots, \varepsilon _ {n})$ justifies $𝔼[\prod _ {i=1}^{n} \exp(a _ {i}\varepsilon _ {i})] = \prod _ {i=1}^{n} 𝔼[\exp(a _ {i}\varepsilon _ {i})]$ (`hansen_2022_probabilitystatistics :: Theorem 4.5`). Combining (B.43) applied to $\lambda a _ {i}$ (${\lambda \gt 0}$) with Chernoff's bound gives Hoeffding's Rademacher tail bound $ℙ[\vert\sum _ {i=1}^{n} a _ {i}\varepsilon _ {i}\vert \gt t] \le 2\exp(-t^{2}/(2\sum _ {i=1}^{n} a _ {i}^{2}))$ for all $t \gt 0$ ($\sum _ {i=1}^{n} a _ {i}^{2} \gt 0$), and Hoeffding's lemma extends (B.43) to any mutually independent centered random variables $X _ {i} \in [c _ {i}, d _ {i}]$ as $𝔼[\exp(\sum _ {i=1}^{n} X _ {i})] \le \exp(\frac{1}{8}\sum _ {i=1}^{n} (d _ {i} - c _ {i})^{2})$ (Boucheron, Lugosi, and Massart (2013, Lemma 2.2) and Boucheron, Lugosi, and Massart (2013, Theorem 2.8); van der Vaart and Wellner (1996, Lemma 2.2.8)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 286-290; proof lines 714-737; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1144-L1173)

---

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

---

### Result (Khintchine's Inequality B.45)

**Depends on:** Definition (B.4 Rademacher random variable), Result (Lyapunov's Inequality B.35), Result (Jensen's Inequality B.2), Theorem 5.1

**Regime.** independent Rademacher random variables varepsilon_1, ..., varepsilon_n; real numbers a_1, ..., a_n; exponent r > 0

**Delivers.** moment bound E&#124;sum\_{i=1}^n a_i varepsilon_i&#124;^r <= K_r (sum\_{i=1}^n a_i^2)^{r/2} with sharp Gaussian constant K_r

**Statement.**
**Khintchine's Inequality**. If $\varepsilon _ {i}$ are independent Rademacher random variables, then for any $r\gt0$ and any real numbers $a _ {i}$,

$$
    𝔼\left\vert\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right\vert^{r} \leq K _ {r}\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{r / 2}, \qquad (\text{B.45})
$$

where $K _ {r}=1$ for $r \leq 2$ and $K _ {r}=2^{r / 2} \Gamma((r+1) / 2)) / \pi^{1 / 2}$ for $r \geq 2$.

**Referenced equations:**

$$
    g\left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) \leq \sum _ {j=1}^{m} a _ {j} g\left(x _ {j}\right) . \qquad (\text{B.2})
$$

$$
    \left(𝔼\Vert X\Vert^{r}\right)^{1 / r} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p} . \qquad (\text{B.35})
$$

**Proof.**
**Proof of Khintchine's Inequality (B.45)**. For $r \leq 2$ by Lyapunov's inequality (B.35)

$$
    \left(𝔼\left\vert\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right\vert^{r}\right)^{1 / r} \leq\left(𝔼\left\vert\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right\vert^{2}\right)^{1 / 2}=\left(\sum _ {i=1}^{n} 𝔼\left[a _ {i}^{2} \mkern0mu \varepsilon _ {i}^{2}\right]\right)^{1 / 2}=\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{1 / 2}
$$

which is (B.45) with $K _ {r}=1$.

Take $r \geq 2$. Let $b _ {i}=a _ {i} /\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{1 / 2}$ so $\sum _ {i=1}^{n} b _ {i}^{2}=1$. Then

$$
    𝔼\left\vert\sum _ {i=1}^{n} a _ {i} \varepsilon _ {i}\right\vert^{r}=\left(\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right)^{r / 2} 𝔼\left\vert\sum _ {i=1}^{n} b _ {i} \varepsilon _ {i}\right\vert^{r} . \qquad (\text{B.71})
$$

We show below that the expectation is bounded by replacing the $b _ {i}$ with the common value $n^{-1 / 2}$. Thus

$$
    \begin{aligned}
    𝔼\left\vert\sum _ {i=1}^{n} b _ {i} \varepsilon _ {i}\right\vert^{r} & \leq 𝔼\left\vert\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \varepsilon _ {i}\right\vert^{r}  \qquad (\text{B.72})\cr
    & \leq \limsup _ {n \rightarrow \infty} 𝔼\left\vert\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \varepsilon _ {i}\right\vert^{r} \cr
    & =𝔼\vert Z\vert^{r}=2^{r / 2} \Gamma((r+1) / 2)) / \pi^{1 / 2} .
    \end{aligned}
$$

The second-to-last equality follows from the central limit theorem and the fact that $\varepsilon _ {i}$ are bounded and thus uniformly integrable. The final equality is Theorem 5.1.4. Together with (B.71) this is (B.45) with $K _ {r}=2^{r / 2} \Gamma((r+1) / 2)) / \pi^{1 / 2}$.

The proof is completed by showing (B.72). Without loss of generality assume $b _ {i} \geq 0$ and are ordered ascending, so that $b _ {1}$ is the smallest and $b _ {n}$ is the largest. The argument below shows that the left side of (B.72) is increased if we replace $b _ {1}$ and $b _ {n}$ by the common value $\sqrt{\left(b _ {1}^{2}+b _ {n}^{2}\right) / 2}$ (which does not alter the sum $\sum _ {i=1}^{n} b _ {i}^{2}$ ). Iteratively this implies (B.72).

Set $S=\sum _ {i=2}^{n-1} b _ {i} \varepsilon _ {i}$. Then

$$
    \begin{aligned}
    𝔼\left[\left\vert\sum _ {i=1}^{n} b _ {i} \varepsilon _ {i}\right\vert^{r} \mid S\right] & =𝔼\left[\left\vert b _ {1} \varepsilon _ {1}+b _ {n} \varepsilon _ {n}+S\right\vert^{r} \mid S\right] \cr
    & =\frac{1}{4}\left[\left\vert b _ {1}+b _ {n}+S\right\vert^{r}+\left\vert b _ {1}-b _ {n}+S\right\vert^{r}+\left\vert-b _ {1}+b _ {n}+S\right\vert^{r}+\left\vert-b _ {1}-b _ {n}+S\right\vert^{r}\right] \cr
    & =g\left(u _ {1}\right)+g\left(u _ {2}\right) \qquad (\text{B.73})
    \end{aligned}
$$

where

$$
    \begin{aligned}
    g(u) & =\frac{1}{4}\left(\vert S+\sqrt{u}\vert^{r}+\vert S-\sqrt{u}\vert^{r}\right) \cr
    u _ {1} & =\left(b _ {1}+b _ {n}\right)^{2} \cr
    u _ {2} & =\left(b _ {n}-b _ {1}\right)^{2} .
    \end{aligned}
$$

The function $g(u)$ is convex on $u \geq 0$ because $S \geq 0$ and $r \geq 2$. (For a formal proof see Whittle (1960, Lemma 1.) Set $c=2\left(b _ {1}^{2}+b _ {n}^{2}\right)$. We find

$$
    \begin{aligned}
    g\left(u _ {1}\right)+g\left(u _ {2}\right) & =g\left(\frac{u _ {1}}{c} w _ {1}+\left(1-\frac{u _ {1}}{c}\right) 0\right)+g\left(\frac{u _ {2}}{c} c+\left(1-\frac{u _ {2}}{c}\right) 0\right) \cr
    & \leq \frac{u _ {1}}{c} g(c)+\left(1-\frac{u _ {1}}{c}\right) g(0)+\frac{u _ {2}}{c} g(c)+\left(1-\frac{u _ {2}}{c}\right) g(0) \cr
    & =g(c)+g(0) .
    \end{aligned}
$$

The inequality is two applications of Jensen's (B.2) and the final equality is $u _ {1}+u _ {2}=c$. Combined with (B.73) we have shown that

$$
    𝔼\left[\left\vert\sum _ {i=1}^{n} b _ {i} \varepsilon _ {i}\right\vert^{r} \mid S\right] \leq g(c)+g(0) .
$$

The right-hand-side is (B.73) when $b _ {1}=b _ {n}=\sqrt{c} / 2$.

This means that the left side of (B.72) can be increased by replacing $b _ {1}$ and $b _ {n}$ by the common value $\sqrt{c} / 2$ as described earlier. Iteratively, we replace the smallest and largest $b _ {i}$ by their common value, with each step increasing the expectation. In the limit we obtain (B.72).

**Note (printed slip).** Both the statement and the proof print an extra closing parenthesis in $K _ r = 2^{r/2}\Gamma((r+1)/2))/\pi^{1/2}$; read $K _ r = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$.

**Note (printed slip).** In the proof, the convexity justification writes $\text{'}S \geq 0$' whereas $S = \sum _ {i=2}^{n-1} b _ i \varepsilon _ i$ can take negative values (since $g(u)$ depends on $S$ only through $\vert S\vert$, convexity on $u \geq 0$ still holds for all $S \in ℝ$), and the next display writes $\text{'}g((u _ 1/c)w _ 1 + (1 - u _ 1/c)0)$' with $w _ 1$ in place of $c$; read $\text{'}g((u _ 1/c)c + (1 - u _ 1/c)0)$'.

**Note (addendum).** Mathematical completion (repair of $2 \lt r \lt 3$ convexity gap, $a = 0$ guard, and complete proof for all $r \gt 0$): Assume $n \ge 1$, $r \gt 0$, $a _ {1}, \dots, a _ {n} \in ℝ$, and mutually independent Rademacher random variables $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ (removing the extra parenthesis in $K _ {r} = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$ for $r \ge 2$). First, if $\sum _ {i=1}^{n} a _ {i}^{2} = 0$, then $a _ {1} = \dots = a _ {n} = 0$ and both sides of (B.45) equal ${0}$ (avoiding division by zero in $b _ {i} = a _ {i}/(\sum _ {j=1}^{n} a _ {j}^{2})^{1/2}$). Second, for $0 \lt r \le 2$, the printed proof via `Result (Lyapunov's Inequality B.35)` ($𝔼\vert\sum _ {i=1}^{n} a _ {i}\varepsilon _ {i}\vert^{r} \le (𝔼\vert\sum _ {i=1}^{n} a _ {i}\varepsilon _ {i}\vert^{2})^{r/2} = (\sum _ {i=1}^{n} a _ {i}^{2})^{r/2}$) is complete with $K _ {r} = 1$. Third, in the printed $r \ge 2$ proof, both the claimed convexity of $g(u) = \frac{1}{4}(\vert S + \sqrt{u}\vert^{r} + \vert S - \sqrt{u}\vert^{r})$ on $[0, \infty)$ (cited from Whittle (1960, Lemma 1), who states $r \ge 3$) and step (B.72) ($𝔼\vert\sum _ {i=1}^{n} b _ {i}\varepsilon _ {i}\vert^{r} \le 𝔼\vert n^{-1/2}\sum _ {i=1}^{n} \varepsilon _ {i}\vert^{r}$) *hold for* $r \ge 3$ *(and at* $r = 2$*) but fail for* $2 \lt r \lt 3$! Indeed, for $s := \vert S\vert \gt 0$ and $0 \lt \sqrt{u} \lt s$, Taylor expansion gives $4g(u) = (s + \sqrt{u})^{r} + (s - \sqrt{u})^{r} = 2s^{r} + r(r-1)s^{r-2}u + \frac{1}{12}r(r-1)(r-2)(r-3)s^{r-4}u^{2} + O(u^{3})$, whose $u^{2}$ coefficient is strictly *negative* when $2 \lt r \lt 3$ ($g^{\prime\prime}(0^{+}) \lt 0$), and at $r = 5/2, n = 3$, $𝒃 = (2^{-1/2}, 2^{-1/2}, 0)^{\prime}$ gives $𝔼\vert\sum _ {i=1}^{3} b _ {i}\varepsilon _ {i}\vert^{5/2} = 2^{1/4} \approx 1.1892 \gt 1.1770 \approx \frac{1}{4}3^{5/4} + \frac{3}{4}3^{-5/4} = 𝔼\vert3^{-1/2}\sum _ {i=1}^{3} \varepsilon _ {i}\vert^{5/2}$, falsifying (B.72)! To complete the proof rigorously: (a) *For* $r \ge 3$, set $f(t) := \vert t\vert^{r} \in C^{2}(ℝ)$ and $h(x) := f(s + x) + f(s - x)$ ($s = \vert S\vert \ge 0, x \ge 0$), so $4g(u) = h(\sqrt{u})$ and $16u^{3/2}g^{\prime\prime}(u) = \psi(\sqrt{u})$ with $\psi(x) := x h^{\prime\prime}(x) - h^{\prime}(x)$; then $\psi(0) = 0$ and for $x \gt 0$ ($x \ne s$), $\psi^{\prime}(x) = x[f^{\prime\prime\prime}(s + x) - f^{\prime\prime\prime}(s - x)] \ge 0$ because $t \mapsto f^{\prime\prime\prime}(t) = r(r-1)(r-2)\vert t\vert^{r-3}\mathop{\mathrm{sgn}}\nolimits(t)$ is nondecreasing on $ℝ$ for $r \ge 3$, proving $g^{\prime\prime}(u) \ge 0$ and hence (B.72). Moreover, for fixed $n$, applying (B.72) in $ℝ^{2n}$ to $(n^{-1/2}, \dots, n^{-1/2}, 0, \dots, 0)^{\prime}$ yields $A _ {n} := 𝔼\vert n^{-1/2}\sum _ {i=1}^{n} \varepsilon _ {i}\vert^{r} \le A _ {2n} \le \dots \le A _ {2^{k}n}$; since $W _ {m} := m^{-1/2}\sum _ {i=1}^{m} \varepsilon _ {i} \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ by `Theorem 6.3` and $\sup _ {m \ge 1} 𝔼\vert W _ {m}\vert^{r+1} =: B \lt \infty$ (proved in (b) below) implies $\vert 𝔼\vert W _ {m}\vert^{r} - 𝔼[\min(\vert W _ {m}\vert^{r}, M)]\vert \le M^{-1/r}B \to 0$ uniformly in $m$ as $M \to \infty$ (Billingsley (1995, Theorem 25.12); cf. `hansen_2022_probabilitystatistics :: Theorem 9.6`), $A _ {n} \le \lim _ {k \to \infty} A _ {2^{k}n} = 𝔼\vert Z\vert^{r} = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$ (since $𝔼\vert Z\vert^{r} = 2(2\pi)^{-1/2}\int _ {0}^{\infty} z^{r}e^{-z^{2}/2}\thinspace dz = 2^{r/2}\pi^{-1/2}\int _ {0}^{\infty} v^{(r-1)/2}e^{-v}\thinspace dv$). (b) *Self-contained sub-Gaussian bound for all* $r \gt 0$ *and sharp* $2 \lt r \lt 3$ *constant*: normalizing $\sum _ {i=1}^{n} b _ {i}^{2} = 1$, `Result (Exponential Inequality B.43)` and `Result (Markov's Inequality (standard form) B.36)` give $ℙ[\vert\sum _ {i=1}^{n} b _ {i}\varepsilon _ {i}\vert \gt t] \le 2\inf _ {\lambda \gt 0} e^{-\lambda t + \lambda^{2}/2} = 2e^{-t^{2}/2}$ ($t \gt 0$), so `Result (Expectation Equality B.26)` yields $𝔼\vert\sum _ {i=1}^{n} b _ {i}\varepsilon _ {i}\vert^{r} = r\int _ {0}^{\infty} t^{r-1}ℙ[\vert\sum _ {i=1}^{n} b _ {i}\varepsilon _ {i}\vert \gt t]\thinspace dt \le 2r\int _ {0}^{\infty} t^{r-1}e^{-t^{2}/2}\thinspace dt = 2^{r/2+1}\Gamma(r/2 + 1) \lt \infty$ for every $r \gt 0$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.1)), while on the remaining interval $2 \lt r \lt 3$ the sharp Gaussian constant $K _ {r} = 2^{r/2}\Gamma((r+1)/2)/\pi^{1/2}$ is established via integral representations of $t \mapsto \vert t\vert^{r}$ and $\log$-concavity in Haagerup (1981, Lemma 1.3) and Haagerup (1981, Theorem 1).

**Note.** In the proof, Theorem 5.1.4 refers to part 4 of Theorem 5.1. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 298-304; proof lines 768-834; manuscript p. 984.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Haagerup, Uffe (1981): “The best constants in the Khintchine inequality,” *Studia Mathematica*, 70, 231-283. · [DOI 10.4064/sm-70-3-231-283](https://doi.org/10.4064/sm-70-3-231-283) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (5) Whittle, Peter (1960): “Bounds for the moments of linear and quadratic forms in independent variables,” *Theory of Probability and Its Applications*, 5, 302-305. · [DOI 10.1137/1105028](https://doi.org/10.1137/1105028)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L2750-L2783). Proved: the inequality for every positive r, with the book's constant except when r lies strictly between 2 and 3, where the constant is larger. Not proved: the book's constant for those r.

---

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

---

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

---

[Previous part](part_03.md) · [Next part](part_05.md)
