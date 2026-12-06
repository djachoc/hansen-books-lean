[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Bahr-Esseen Inequality B.42)

**Depends on:** Result (Loève's cr Inequality B.5), Result (Jensen's Inequality B.27)

**Regime.** independent scalar random variables X_1, ..., X_n; E[X_i] = 0; exponent 0 < r <= 2

**Delivers.** moment bound E&#124;sum\_{i=1}^n X_i&#124;^r <= 2 sum\_{i=1}^n E&#124;X_i&#124;^r

**Statement.**
**Bahr-Esseen Inequality**. If $X _ {i} \in ℝ$ are independent and $𝔼\left[X _ {i}\right]=0$, then for any $0\lt r \leq 2$,

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq 2 \sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r} . \qquad (\text{B.42})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (\text{B.5})
$$

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

**Proof.**
**Proof of Bahr-Esseen Inequality (B.42)**. Our proof is taken from von Bahr and Esseen (1965). For $0\lt r \leq 1$ (B.42) holds by the $c _ {r}$ inequality (B.5). For $r=2$, (B.42) holds by independence and direct calculation. We thus focus on the case $1\lt r\lt2$.

We start with a characterization of an absolute moment. Define the generalized cosine integral

$$
    K(r)=\int _ {0}^{\infty} t^{-(r+1)}(1-\cos (t)) d t \qquad (\text{B.59})
$$

which is finite for $0\lt r\lt2$. Making the change of variable $t=s x$ and rearranging we obtain

$$
    \vert x\vert^{r}=K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}(1-\cos (t x)) d t .
$$

Let $C _ {i}(t)$ denote the characteristic function of $X _ {i}$ and let $R _ {i}(t)=𝔼\left[\cos \left(t X _ {i}\right)\right]$ denote its real part. Thus for any $0\lt r\lt2$

$$
    𝔼\left\vert X _ {i}\right\vert^{r}=K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-R _ {i}(t)\right) d t . \qquad (\text{B.60})
$$

Let $Y _ {i}$ be an independent copy of $X _ {i}$. The characteristic function of $X _ {i}-Y _ {i}$ is $C _ {i}(t) C _ {i}(-t)=\left\vert C _ {i}(t)\right\vert^{2}$. The facts $\left\vert C _ {i}(t)\right\vert^{2} \geq\left\vert R _ {i}(t)\right\vert^{2}$ and $\left\vert R _ {i}(t)\right\vert \leq 1$ imply

$$
    1-\left\vert C _ {i}(t)\right\vert^{2} \leq 1-R _ {i}(t)^{2}=\left(1-R _ {i}(t)\right)\left(1+R _ {i}(t)\right) \leq 2\left(1-R _ {i}(t)\right) . \qquad (\text{B.61})
$$

Using the characterization (B.60), (B.61), and (B.60) again we find that for $0\lt r\lt2$

$$
    \begin{aligned}
    𝔼\left\vert X _ {i}-Y _ {i}\right\vert^{r} & =K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-\left\vert C _ {i}(t)\right\vert^{2}\right) d t \cr
    & \leq 2 \sum _ {i=1}^{n} K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-R _ {i}(t)\right) d t \cr
    & =2 𝔼\left\vert X _ {i}\right\vert^{r} . \qquad (\text{B.62})
    \end{aligned}
$$

Let $𝔼 _ {Y}$ denote expectation over $Y _ {i}$. Since $X _ {i}$ and $Y _ {i}$ have the same distribution, $𝔼 _ {Y}\left[Y _ {i}\right]=0$. Using Jensen's inequality (B.27) because $\vert u\vert^{r}$ is convex for $r \geq 1$,

$$
    \begin{aligned}
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} & =𝔼\left\vert 𝔼 _ {Y} \sum _ {i=1}^{n}\left(X _ {i}-Y _ {i}\right)\right\vert^{r} \cr
    & \leq 𝔼\left[𝔼 _ {Y}\left\vert\sum _ {i=1}^{n}\left(X _ {i}-Y _ {i}\right)\right\vert^{r}\right] \cr
    & =𝔼\left\vert\sum _ {i=1}^{n} Z _ {i}\right\vert^{r} \qquad (\text{B.63})
    \end{aligned}
$$

where the final equality sets $Z _ {i}=X _ {i}-Y _ {i}$.

Since the $Z _ {i}$ are mutually independent, the characteristic function of $\sum _ {i=1}^{n} Z _ {i}$ is $\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2}$, which is real. We next employ the following inequality. If $\left\vert a _ {i}\right\vert \leq 1$ then

$$
    1-\prod _ {i=1}^{n} a _ {i} \leq \sum _ {i=1}^{n}\left(1-a _ {i}\right) . \qquad (\text{B.64})
$$

To establish (B.64) first do so for $n=2$ and then apply induction. The inequality follows from $0 \leq \left(1-a _ {1}\right)\left(1-a _ {2}\right)=1-a _ {1}-a _ {2}+a _ {1} a _ {2}$ and rearranging. Since $\left\vert C _ {i}(t)\right\vert \leq 1$ (B.64) implies

$$
    1-\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2} \leq \sum _ {i=1}^{n}\left(1-\left\vert C _ {i}(t)\right\vert^{2}\right) . \qquad (\text{B.65})
$$

Recalling the characterization (B.60) and the fact that the the characteristic function of $\sum _ {i=1}^{n} Z _ {i}$ is $\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2}$, applying (B.65), and then using (B.60) again

$$
    \begin{aligned}
    𝔼\left\vert\sum _ {i=1}^{n} Z _ {i}\right\vert^{r} & =K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-\prod _ {i=1}^{n}\left\vert C _ {i}(t)\right\vert^{2}\right) d t \cr
    & \leq \sum _ {i=1}^{n} K(r)^{-1} \int _ {0}^{\infty} t^{-(r+1)}\left(1-\left\vert C _ {i}(t)\right\vert^{2}\right) d t \cr
    & =\sum _ {i=1}^{n} 𝔼\left\vert Z _ {i}\right\vert^{r} \cr
    & =\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}-Y _ {i}\right\vert^{r} \cr
    & \leq 2 \sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r} .
    \end{aligned}
$$

The final inequality is (B.62). Combined with (B.63) this is (B.42).

**Note (printed slip).** The middle line of display (B.62) includes an extraneous $\sum _ {i=1}^n$ in a bound for a single index $i$; read $2 K(r)^{-1} \int _ 0^\infty t^{-(r+1)}(1 - R _ i(t))\thinspace dt$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and Borel-measurable real random variables $X _ {1}, \dots, X _ {n}$ with $𝔼\vert X _ {i}\vert^{r} \lt \infty$ ($1 \le i \le n$; if $\sum _ {i=1}^{n} 𝔼\vert X _ {i}\vert^{r} = \infty$, (B.42) holds trivially). Notice two distinct regimes in $0 \lt r \le 2$: for $0 \lt r \le 1$, `Result (Loève's cr Inequality B.5)` gives $\vert\sum _ {i=1}^{n} X _ {i}\vert^{r} \le \sum _ {i=1}^{n} \vert X _ {i}\vert^{r}$ pointwise and hence $𝔼\vert\sum _ {i=1}^{n} X _ {i}\vert^{r} \le \sum _ {i=1}^{n} 𝔼\vert X _ {i}\vert^{r} \le 2\sum _ {i=1}^{n} 𝔼\vert X _ {i}\vert^{r}$ *without* needing independence or $𝔼[X _ {i}] = 0$ (which need not even exist when $0 \lt r \lt 1$ and $𝔼\vert X _ {i}\vert = \infty$); for $1 \lt r \le 2$, `Result (Lyapunov's Inequality B.35)` ensures $𝔼\vert X _ {i}\vert \le (𝔼\vert X _ {i}\vert^{r})^{1/r} \lt \infty$ so $𝔼[X _ {i}] = 0$ is well-defined, and both mutual independence and $𝔼[X _ {i}] = 0$ are essential (for the independent but uncentred $X _ {i} \equiv 1$ and $r = 3/2$, $n^{3/2} \gt 2n$ for $n \ge 5$; the centred but dependent choice $X _ {i} := \eta$ for a single Rademacher variable $\eta$ gives the same numbers, since $𝔼\vert n\eta\vert^{3/2} = n^{3/2}$). In the $1 \lt r \lt 2$ proof: $K(r) = \int _ {0}^{\infty} u^{-(r+1)}(1 - \cos u)\thinspace du \in (0, \infty)$ converges because $0 \le 1 - \cos u \le u^{2}/2$ on $(0, 1]$ gives $\int _ {0}^{1} \frac{1}{2}u^{1-r}\thinspace du = \frac{1}{2(2-r)} \lt \infty$ ($r \lt 2$) and $0 \le 1 - \cos u \le 2$ on $[1, \infty)$ gives $\int _ {1}^{\infty} 2u^{-(r+1)}\thinspace du = \frac{2}{r} \lt \infty$ ($r \gt 0$); the change of variable in $\vert x\vert^{r} = K(r)^{-1}\int _ {0}^{\infty} t^{-(r+1)}(1 - \cos(tx))\thinspace dt$ holds trivially at $x = 0$ and uses $u = t\vert x\vert$ ($t = u/\vert x\vert$, $dt = \vert x\vert^{-1}\thinspace du$, and $\cos(-u) = \cos u$, rather than the printed $t = s x$) for $x \ne 0$; and Tonelli's theorem justifies interchanging $𝔼$ and $\int _ {0}^{\infty}$ in (B.59)–(B.62) because $t^{-(r+1)}(1 - \cos(tS _ {n})) \ge 0$. By von Bahr and Esseen (1965, Theorem 2) (see also Hall and Heyde (1980, Section 2.6)), (B.42) with the same constant ${2}$ extends from independent summands to any martingale difference sequence $(X _ {i}, ℱ _ {i}) _ {i=1}^{n}$ ($𝔼[X _ {i} \mid ℱ _ {i-1}] = 0$) with $1 \le r \le 2$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 271-275; proof lines 640-712; manuscript p. 983.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) von Bahr, Bengt and Carl-Gustav Esseen (1965): “Inequalities for the $r^{t h}$ absolute moment of a sum of random variables, $1 \le r \le 2$,” *The Annals of Mathematical Statistics*, 36, 299-303. · [DOI 10.1214/aoms/1177700291](https://doi.org/10.1214/aoms/1177700291)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L897-L1049). Also: [`result_bahr_esseen_inequality_b_le_one`](../../../lean/Hansen_METRICS/AppB/TailAndMaximalInequalities.lean#L1051-L1099)
