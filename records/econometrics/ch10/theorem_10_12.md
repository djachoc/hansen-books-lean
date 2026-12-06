[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.12

**Depends on:** Definition (10.14 trimmed bootstrap variance), Theorem 10.7, Theorem 10.9, Result (10.13 variance consistency for the mean), Theorem 10.2, Theorem 6.13, Theorem 6.14, Theorem 6.15

**Regime.** i.i.d. smooth-function model, stated diverging trimming sequence; inherited: Theorem 10.7.

**Delivers.** Bootstrap consistency of the trimmed variance for the asymptotic variance.

**Statement.**
**Theorem 10.12** Under the assumptions of Theorem 10.7, $\widehat{𝑽} _ {\theta}^{\text {boot }, \tau} \underset{p^{\ast}}{\longrightarrow} 𝑽 _ {\theta}$.

**Referenced equations:**

$$
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right]=n^{2} 𝔼^{\ast}\left[\left(\bar{Y}^{\ast}-\bar{Y}\right)^{4}\right]=O _ {p}(1) . \qquad (10.17)
$$

$$
    ℙ\left[\left\Vert\sum _ {i=1}^{n} X _ {i}\right\Vert\gt\epsilon\right] \leq 2 m \exp \left(-\frac{\epsilon^{2}}{4 m^{2} \bar{\sigma}^{2}+4 m M \epsilon}\right) . \qquad (\text{B.41})
$$

**Proof.**
We show that $𝔼^{\ast}\left\Vert Z _ {n}^{\ast \ast}\right\Vert^{4}=O _ {p}(1)$. Theorem 6.13 shows that $Z _ {n}^{\ast \ast}$ is uniformly square integrable. Since $Z _ {n}^{\ast \ast} \xrightarrow[d^{\ast}]{ } Z$, Theorem 6.14 implies that $\mathop{\mathrm{var}}\nolimits\left[Z _ {n}^{\ast \ast}\right] \rightarrow \mathop{\mathrm{var}}\nolimits[Z]=𝑽 _ {\beta}$ as stated.

Set $h _ {i}=h\left(Y _ {i}\right)$. Since $𝑮(x)=\frac{\partial}{\partial x} g(x)^{\prime}$ is continuous in a neighborhood of $\mu$, there exists ${\eta\gt0}$ and $M\lt\infty$ such that $\Vert x-\mu\Vert \leq 2 \eta$ implies $\mathop{\mathrm{tr}}\nolimits\left(𝑮(x)^{\prime} 𝑮(x)\right) \leq M$. By the WLLN and bootstrap WLLN there is an $n$ sufficiently large such that $\left\Vert\bar{h} _ {n}-\mu\right\Vert \leq \eta$ and $\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert \leq \eta$ with probability exceeding $1-\eta$. On this event, $\left\Vert x-\bar{h} _ {n}\right\Vert \leq \eta$ implies $\mathop{\mathrm{tr}}\nolimits\left(𝑮(x)^{\prime} 𝑮(x)\right) \leq M$. Using the mean-value theorem at a point $\zeta _ {n}^{\ast}$ intermediate between $\bar{h} _ {n}^{\ast}$ and $\bar{h} _ {n}$

$$
    \begin{aligned}
    \left\Vert Z _ {n}^{\ast \ast}\right\Vert^{4} \mathbb{1}\left\lbrace\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert \leq \eta\right\rbrace & \leq n^{2}\left\Vert g\left(\bar{h} _ {n}^{\ast}\right)-g\left(\bar{h} _ {n}\right)\right\Vert^{4} \mathbb{1}\left\lbrace\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert \leq \eta\right\rbrace \cr
    & \leq n^{2}\left\Vert 𝑮\left(\zeta _ {n}^{\ast}\right)^{\prime}\left(\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right)\right\Vert^{4} \cr
    & \leq M^{2} n^{2}\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert^{4} .
    \end{aligned}
$$

Then

$$
    \begin{aligned}
    𝔼^{\ast}\left\Vert Z _ {n}^{\ast \ast}\right\Vert^{4} & \leq 𝔼^{\ast}\left[\left\Vert Z _ {n}^{\ast \ast}\right\Vert^{4} \mathbb{1}\left\lbrace\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert \leq \eta\right\rbrace\right]+\tau _ {n}^{4} 𝔼^{\ast}\left[\mathbb{1}\left\lbrace\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert\gt\eta\right\rbrace\right] \cr
    & \leq M^{2} n^{2} 𝔼^{\ast}\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert^{4}+\tau _ {n}^{4} ℙ^{\ast}\left(\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert\gt\eta\right) . \qquad (10.37)
    \end{aligned}
$$

In (10.17) we showed that the first term in (10.37) is $O _ {p}(1)$ in the scalar case. The vector case follows by element-by-element expansion.

Now take the second term in (10.37). We apply Bernstein's inequality for vectors (B.41). Note that $\bar{h} _ {n}^{\ast}-\bar{h} _ {n}=n^{-1} \sum _ {i=1}^{n} u _ {i}^{\ast}$ with $u _ {i}^{\ast}=h _ {i}^{\ast}-\bar{h} _ {n}$ and $j^{t h}$ element $u _ {j i}^{\ast}=h _ {j i}^{\ast}-\bar{h} _ {j n}$. The $u _ {i}^{\ast}$ are i.i.d., mean zero, $𝔼^{\ast}\left[u _ {j i}^{\ast 2}\right]=\widehat{\sigma} _ {j}^{2}=O _ {p}(1)$, and satisfy the bound $\left\vert u _ {j i}^{\ast}\right\vert \leq 2 \max _ {i, j}\left\vert h _ {j i}\right\vert=B _ {n}$, say. Bernstein's inequality states that

$$
    ℙ^{\ast}\left[\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert\gt\eta\right] \leq 2 m \exp \left(-n^{1 / 2} \frac{\eta^{2}}{2 m^{2} n^{-1 / 2} \max _ {j} \widehat{\sigma} _ {j}^{2}+2 m n^{-1 / 2} B _ {n} \eta / 3}\right) . \qquad (10.38)
$$

Theorem 6.15 shows that $n^{-1 / 2} B _ {n}=o _ {p}(1)$. Thus the expression in the denominator of the parentheses in (10.38) is $o _ {p}(1)$ as $n \rightarrow \infty$, . It follows that for $n$ sufficiently large (10.38) is $O _ {p}\left(\exp \left(-n^{1 / 2}\right)\right)$. Hence the second term in (10.37) is $O _ {p}\left(\exp \left(-n^{1 / 2}\right)\right) o _ {p}\left(\exp \left(-n^{1 / 2}\right)\right)=o _ {p}(1)$ by the assumption on $\tau _ {n}$.

We have shown that the two terms in (10.37) are each $O _ {p}(1)$. This completes the proof.

**Note (printed slip).** The first paragraph of the proof ends $\text{“}\mathop{\mathrm{var}}\nolimits\left[Z _ {n}^{\ast \ast}\right] \rightarrow \mathop{\mathrm{var}}\nolimits[Z]=𝑽 _ {\beta}$ as stated”. Read $𝑽 _ {\theta}$: $Z$ is the $\mathrm{N}\left(0, 𝑽 _ {\theta}\right)$ limit of $\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)$, and the theorem states convergence to $𝑽 _ {\theta}$.

**Note (addendum).** The last step of the proof does not follow as printed. The second term of (10.37) is $\tau _ {n}^{4} ℙ^{\ast}\left(\left\Vert\bar{h} _ {n}^{\ast}-\bar{h} _ {n}\right\Vert\gt\eta\right)$, and the proof writes it as $O _ {p}\left(\exp \left(-n^{1 / 2}\right)\right) o _ {p}\left(\exp \left(-n^{1 / 2}\right)\right)=o _ {p}(1)$ “by the assumption on $\tau _ {n}$”. The first factor stands for $\tau _ {n}^{4}$, which grows with $n$ rather than decays. Under the stated assumption $\tau _ {n}=O\left(e^{n / 8}\right)$, $\tau _ {n}^{4}$ can be as large as $e^{n / 2}$, while the bound (10.38) is shown only to be smaller than $\exp \left(-c n^{1 / 2}\right)$ for each fixed $c$; the product $e^{n / 2} \exp \left(-c n^{1 / 2}\right)$ does not tend to zero. The step as written goes through when $\tau _ {n}^{4}=O\left(\exp \left(c n^{1 / 2}\right)\right)$ for some $c$, that is when $\tau _ {n}$ grows no faster than the exponential of a multiple of $n^{1 / 2}$.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.12`): Three repairs make the printed proof completely rigorous in Lean 4: (1) **Trimming growth rate $\tau _ n$:** As noted in the addendum, under $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$ alone, $\tau _ n = O(e^{n/8})$ is not justified by the printed proof (the bound (10.37) can diverge; the theorem itself is unproved, not disproved, at this rate)—indeed if $Y _ i$ has density $\propto \vert y\vert^{-3}(\log\vert y\vert)^{-2}$ on $\vert y\vert \ge 2$ ($𝔼[Y _ i^2] \lt \infty$), $\max _ {1 \le i \le n} Y _ i \ge n^{1/2}/(\log n)^2$ w.p.a. ${1}$, and the event that this maximum is resampled $k _ n = \lceil 2\eta n^{1/2}(\log n)^2 \rceil$ times has $\mathop{\mathrm{Binomial}}\nolimits(n, 1/n)$ conditional probability $\binom{n}{k _ n} n^{-k _ n}(1 - 1/n)^{n - k _ n} \sim \exp(-k _ n \log k _ n + O(k _ n)) = \exp(-\eta n^{1/2}(\log n)^3(1 + o(1))) \gg e^{-n/2}$, which makes $\tau _ n^4 ℙ^\ast(\Vert\bar{h} _ n^\ast - \bar{h} _ n\Vert \gt \eta) \to \infty$ when $\tau _ n = e^{n/8}$! Replace $\tau _ n = O(e^{n/8})$ by **$\tau _ n \to \infty$ with $\tau _ n = O(\exp(c n^{1/2}))$ for some $c \in (0, \infty)$** (or retain $\tau _ n = O(\exp(c _ 0 n))$ under bounded $\Vert h(Y _ 1)\Vert \le B \lt \infty$ a.s. with $4 c _ 0 \lt \eta^2 / (4 m^2 \sigma _ {\max}^2 + 8 m B \eta)$, the constant that (B.41) gives with $M = 2B$): under $\tau _ n = O(\exp(c n^{1/2}))$, since $n^{-1/2}\max _ j \widehat{\sigma} _ j^2 = o _ p(1)$ and $n^{-1/2} B _ n = o _ p(1)$ by `Theorem 6.15` on $\Vert h(Y _ i)\Vert^2$, the denominator in (10.38) (using `Result (Bernstein's Inequality for Vectors B.41)` with $\epsilon = n\eta$, $\bar{\sigma}^2 = n\max _ j \widehat{\sigma} _ j^2$, $M = B _ n$, which carries constant ${4}$ rather than ${2}$ in the exponent) is $D _ n = o _ p(1)$, so $ℙ^\ast(\Vert\bar{h} _ n^\ast - \bar{h} _ n\Vert \gt \eta) \le 2m \exp(-n^{1/2}\eta^2 / D _ n)$ and hence $\tau _ n^4 ℙ^\ast(\Vert\bar{h} _ n^\ast - \bar{h} _ n\Vert \gt \eta) \le O(1)\exp(n^{1/2}(4c - \eta^2/D _ n)) \xrightarrow{p} 0$ because $\eta^2/D _ n \xrightarrow{p} +\infty$. *(2) Verification that* $Z _ n^{\ast\ast} \xrightarrow{d^\ast} Z \sim \mathrm{N}(0, 𝑽 _ \theta)$: Write $Z _ n^{\ast\ast} - Z _ n^\ast = -Z _ n^\ast \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert \gt \tau _ n\rbrace$; for any ${\epsilon \gt 0}$, $\lbrace\Vert Z _ n^{\ast\ast} - Z _ n^\ast\Vert \gt \epsilon\rbrace \subset \lbrace\Vert Z _ n^\ast\Vert \gt \tau _ n\rbrace$, and for any fixed continuity radius $R \gt 0$ of $\Vert Z\Vert$, once $\tau _ n \ge R$ we have $ℙ^\ast(\Vert Z _ n^\ast\Vert \gt \tau _ n) \le ℙ^\ast(\Vert Z _ n^\ast\Vert \gt R) \xrightarrow{p} ℙ(\Vert Z\Vert \gt R)$ by `Theorem 10.7` and `Theorem 10.5`, which vanishes as $R \to \infty$, proving $Z _ n^{\ast\ast} - Z _ n^\ast \xrightarrow{p^\ast} 0$ and thus $Z _ n^{\ast\ast} \xrightarrow{d^\ast} Z$ by Bootstrap Slutsky (`Definition 10.2`). *(3) Vector fourth moment and `Theorem 10.9`:* In (10.37) (valid conditionally on the event $E _ n = \lbrace\Vert\bar{h} _ n - \mu\Vert \le \eta\rbrace$ with $ℙ(E _ n) \to 1$), Loève's $c _ r$ inequality gives $n^2 𝔼^\ast[\Vert\bar{h} _ n^\ast - \bar{h} _ n\Vert^4] \le m \sum _ {j=1}^m n^2 𝔼^\ast[\vert\bar{h} _ {jn}^\ast - \bar{h} _ {jn}\vert^4] = O _ p(1)$ by (10.17), so $𝔼^\ast[\Vert Z _ n^{\ast\ast}\Vert^4] = O _ p(1)$, establishing conditional uniform integrability in probability of $\Vert Z _ n^{\ast\ast}\Vert^2$ and hence $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau} = \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}] \xrightarrow{p^\ast} 𝑽 _ \theta$ by `Theorem 10.9`.

**Note.** Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 728-728; proof lines 1731-1762; manuscript p. 276.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/TrimmedBootstrapVariance.lean#L362-L386)
