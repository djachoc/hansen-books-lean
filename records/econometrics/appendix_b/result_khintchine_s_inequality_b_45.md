[Econometrics: records](../README.md) / [`appendix_b`](README.md)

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
