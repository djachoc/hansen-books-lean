[Econometrics: records](../README.md) / [`appendix_b`](README.md)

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
