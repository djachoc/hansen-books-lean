[Econometrics: records](../README.md) / [`ch10`](../ch10.md) / part 4 of 7

### Theorem 10.10

**Depends on:** Theorem 10.7, Theorem 10.9, Theorem 10.20

**Regime.** i.i.d. smooth-function model, some globally bounded derivative of positive integer order; inherited: Theorem 10.7.

**Delivers.** Uniform square integrability and consistency of the bootstrap variance.

**Statement.**
**Theorem 10.10** In the smooth function model of Theorem 10.7, if for some $p \geq 1$ the $p^{t h}$-order derivatives of $g(x)$ are bounded, then $Z _ {n}^{\ast}=\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)$ is uniformly square integrable and the bootstrap estimator of variance is consistent as in Theorem 10.9.

**Referenced equations:**

$$
    𝔼\left\vert\sum _ {i=1}^{n} X _ {i}\right\vert^{r} \leq R _ {r}\left\lbrace\left(\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right]\right)^{r / 2}+\sum _ {i=1}^{n} 𝔼\left\vert X _ {i}\right\vert^{r}\right\rbrace . \qquad (\text{B.50})
$$

**Proof.**
For notational simplicity assume $\theta$ and $\mu$ are scalar. Set $h _ {i}=h\left(Y _ {i}\right)$. The assumption that the $p^{t h}$ derivative of $g(u)$ is bounded implies $\left\vert g^{(p)}(u)\right\vert \leq C$ for some $C\lt\infty$. Taking a $p^{t h}$ order Taylor series expansion

$$
    \widehat{\theta}^{\ast}-\widehat{\theta}=g\left(\bar{h}^{\ast}\right)-g(\bar{h})=\sum _ {j=1}^{p-1} \frac{g^{(j)}(\bar{h})}{j!}\left(\bar{h}^{\ast}-\bar{h}\right)^{j}+\frac{g^{(p)}\left(\zeta _ {n}^{\ast}\right)}{p!}\left(\bar{h}^{\ast}-\bar{h}\right)^{p}
$$

where $\zeta _ {n}^{\ast}$ lies between $\bar{h}^{\ast}$ and $\bar{h}$. This implies

$$
    \left\vert z _ {n}^{\ast}\right\vert=\sqrt{n}\left\vert\widehat{\theta}^{\ast}-\widehat{\theta}\right\vert \leq \sqrt{n} \sum _ {j=1}^{p} c _ {j}\left\vert\bar{h}^{\ast}-\bar{h}\right\vert^{j}
$$

where $c _ {j}=\left\vert g^{(j)}(\bar{h})\right\vert / j!$ for $j\lt p$ and $c _ {p}=C / p!$. We find that the fourth central moment of the normalized bootstrap estimator $Z _ {n}^{\ast}=\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)$ satisfies the bound

$$
    𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right] \leq \sum _ {r=4}^{4 p} a _ {r} n^{2} 𝔼^{\ast}\left\vert\bar{h}^{\ast}-\bar{h}\right\vert^{r} \qquad (10.35)
$$

where the coefficients $a _ {r}$ are products of the coefficients $c _ {j}$ and hence each $O _ {p}(1)$. We see that $𝔼^{\ast}\left[Z _ {n}^{\ast 4}\right]= O _ {p}(1)$ if $n^{2} 𝔼^{\ast}\left\vert\bar{h}^{\ast}-\bar{h}\right\vert^{r}=O _ {p}(1)$ for $r=4, \ldots, 4 p$.

We show this holds for any $r \geq 4$ using Rosenthal's inequality (B.50), which states that for each $r$ there is a constant $R _ {r}\lt\infty$ such that

$$
    \begin{aligned}
    n^{2} 𝔼^{\ast}\left\vert\bar{h}^{\ast}-\bar{h}\right\vert^{r} & =n^{2-r} 𝔼^{\ast}\left\vert\sum _ {i=1}^{n}\left(h _ {i}^{\ast}-\bar{h}\right)\right\vert^{r} \cr
    & \leq n^{2-r} R _ {r}\left\lbrace\left(n 𝔼^{\ast}\left(h _ {i}^{\ast}-\bar{h}\right)^{2}\right)^{r / 2}+n 𝔼^{\ast}\left\vert h _ {i}^{\ast}-\bar{h}\right\vert^{r}\right\rbrace \cr
    & =R _ {r}\left\lbrace n^{2-r / 2} \widehat{\sigma}^{r}+\frac{1}{n^{r-2}} \sum _ {i=1}^{n}\left\vert h _ {i}-\bar{h}\right\vert^{r}\right\rbrace . \qquad (10.36)
    \end{aligned}
$$

Since $𝔼\left[h _ {i}^{2}\right]\lt\infty, \widehat{\sigma}^{2}=O _ {p}(1)$, so the first term in (10.36) is $O _ {p}(1)$. Also, by the Marcinkiewicz WLLN (Theorem 10.20), $n^{-r / 2} \sum _ {i=1}^{n}\left\vert h _ {i}-\bar{h}\right\vert^{r}=o _ {p}(1)$ for any $r \geq 1$, so the second term in (10.36) is $o _ {p}(1)$ for $r \geq 4$. Thus for all $r \geq 4$, (10.36) is $O _ {p}(1)$ and thus (10.35) is $O _ {p}(1)$. We deduce that $Z _ {n}^{\ast}$ is uniformly square integrable, and the bootstrap estimate of variance is consistent.

This argument can be extended to vector-valued means and estimates.

**Note (addendum).** The proof says that $n^{-r / 2} \sum _ {i=1}^{n}\left\vert h _ {i}-\bar{h}\right\vert^{r}=o _ {p}(1)$ “for any $r \geq 1$” by the Marcinkiewicz WLLN. Theorem 10.20, used with exponent $r / 2$ on the squared deviations, gives this only when $r / 2\gt1$, that is for $r\gt2$; at $r=2$ the expression is the sample variance $\widehat{\sigma}^{2}$, which does not vanish. The proof uses the bound only for $r \geq 4$, so its conclusion is unaffected.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.10`): Assume $g \in C^p(ℝ^m, ℝ^k)$ for some integer $p \ge 1$ with globally bounded $p$-th order partial derivatives $\max _ {\vert\alpha\vert = p} \sup _ {u \in ℝ^m} \Vert\partial^\alpha g(u)\Vert \le C \lt \infty$, and $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$. To extend the scalar proof cleanly to vector-valued $h _ i = h(Y _ i) \in ℝ^m$ and $g : ℝ^m \to ℝ^k$: by multivariate Taylor's theorem with integral remainder along $\bar{h} + t(\bar{h}^\ast - \bar{h})$, $\Vert Z _ n^\ast\Vert = \sqrt{n}\Vert g(\bar{h}^\ast) - g(\bar{h})\Vert \le \sqrt{n}\sum _ {j=1}^p c _ {n,j} \Vert\bar{h}^\ast - \bar{h}\Vert^j$ where $c _ {n,j} = O _ p(1)$ for $1 \le j \lt p$ (by continuity of $\partial^\alpha g$ at $\mu$ and $\bar{h} \xrightarrow{p} \mu$) and $c _ {n,p} \le m^{p/2} C / p!$. By Loève's $c _ r$ inequality (`Result (Loève's cr Inequality B.5)`), $\Vert Z _ n^\ast\Vert^4 \le p^3 \sum _ {j=1}^p c _ {n,j}^4 n^2 \Vert\bar{h}^\ast - \bar{h}\Vert^{4j}$ and $\Vert\bar{h}^\ast - \bar{h}\Vert^r \le m^{r/2 - 1} \sum _ {\ell=1}^m \vert\bar{h} _ \ell^\ast - \bar{h} _ \ell\vert^r$ for $r = 4j \ge 4$. Applying scalar Rosenthal's inequality (`Result (Rosenthal's Inequality B.50)`) conditionally to each coordinate $\ell \in \lbrace1, \dots, m\rbrace$ gives $n^2 𝔼^\ast[\vert\bar{h} _ \ell^\ast - \bar{h} _ \ell\vert^r] \le R _ r \negthinspace\left\lbrace n^{2 - r/2} \widehat{\sigma} _ \ell^r + n^{2 - r}\sum _ {i=1}^n \vert h _ {\ell i} - \bar{h} _ \ell\vert^r\right\rbrace$; for $r \ge 4$, $2 - r/2 \le 0$ so $n^{2 - r/2}\widehat{\sigma} _ \ell^r = O _ p(1)$, while setting $u _ i = \vert h _ {\ell i} - \mu _ \ell\vert^2$ (i.i.d. in $L^1(ℙ)$ since $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$) and $s = r/2 \ge 2 \gt 1$ in `Theorem 10.20` yields $n^{-r/2}\sum _ {i=1}^n \vert h _ {\ell i} - \bar{h} _ \ell\vert^r \le 2^{r-1} n^{-s}\sum _ {i=1}^n u _ i^s + 2^{r-1} n^{1 - r/2}\vert\bar{h} _ \ell - \mu _ \ell\vert^r = o _ p(1) + O _ p(n^{1 - r}) = o _ p(1)$, and since $2 - r \le -r/2$ for $r \ge 4$, the second term is $o _ p(1)$. Hence $𝔼^\ast[\Vert Z _ n^\ast\Vert^4] = O _ p(1)$, which implies conditional uniform integrability in probability of $\Vert Z _ n^\ast\Vert^2$ ($𝔼^\ast[\Vert Z _ n^\ast\Vert^2 \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert^2 \gt M\rbrace] \le M^{-1}𝔼^\ast[\Vert Z _ n^\ast\Vert^4] = M^{-1} O _ p(1){}$) and thus consistency of $\widehat{𝑽} _ \theta^{\mathrm{boot}}$ by `Theorem 10.7` and `Theorem 10.9`.

**Note.** Section 10.13 Consistency of the Bootstrap Estimate of Variance. Source passage: Ch_10/Ch_10.md, lines 695-695; proof lines 1697-1729; manuscript p. 275.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/SmoothBootstrapVariance.lean#L65-L138). Also: [`theorem_10_10_replications`](../../../lean/Hansen_METRICS/Ch10/SmoothBootstrapVariance.lean#L140-L165)

---

### Definition (10.14 trimmed bootstrap variance)

**Depends on:** Definition (10.13 normalized bootstrap variance estimator)

**Statement.**
In these cases it is preferred to use a trimmed estimator of bootstrap variance. Let $\tau _ {n} \rightarrow \infty$ be a sequence of positive trimming numbers satisfying $\tau _ {n}=O\left(e^{n / 8}\right)$. Define the trimmed statistic

$$
    Z _ {n}^{\ast \ast}=Z _ {n}^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace .
$$

The trimmed bootstrap estimator of variance is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta}^{\text {boot }, \mathrm{B}, \tau} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(Z _ {n}^{\ast \ast}(b)-Z _ {n}^{\ast \ast}\right)\left(Z _ {n}^{\ast \ast}(b)-Z _ {n}^{\ast \ast}\right)^{\prime} \cr
    Z _ {n}^{\ast \ast} & =\frac{1}{B} \sum _ {b=1}^{B} Z _ {n}^{\ast \ast}(b) .
    \end{aligned}
$$

**Note (printed slip).** In the display defining the trimmed bootstrap estimator of variance, the average of the $B$ trimmed draws is printed with the same symbol $Z _ {n}^{\ast \ast}$ as a single trimmed draw: on the left of the second line and as the term subtracted in both factors of the first line. Read it there with a bar, $\bar{Z} _ {n}^{\ast \ast}=\frac{1}{B} \sum _ {b=1}^{B} Z _ {n}^{\ast \ast}(b)$.

**Note (addendum).** Mathematical completion: Note carefully that under the minimal second-moment hypothesis $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$ of `Theorem 10.7`, the growth rate $\tau _ n = O(e^{n/8})$ permitted here is valid when $h(Y _ 1)$ is bounded (or sub-Gaussian with small variance relative to the local smoothness radius $\eta$), whereas under $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$ alone the sharp admissible rate proved by Bernstein's inequality in `Theorem 10.12` is $\tau _ n = O(\exp(c n^{1/2}))$ for any $c \gt 0$ (which includes every polynomial schedule $\tau _ n = c _ 0 n^\kappa$, ${\kappa \gt 0}$, used in practice); for every finite $\tau _ n \gt 0$, $\Vert Z _ n^{\ast\ast}\Vert \le \tau _ n$ deterministically, ensuring all conditional moments of $Z _ n^{\ast\ast}$ exist and are bounded by $\tau _ n^r$ on every sample.

**Note.** Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 707-720; manuscript p. 276.

---

### Theorem 10.11

**Depends on:** Definition (10.14 trimmed bootstrap variance), Theorem 10.2

**Regime.** Independent replications of the bounded trimmed statistic at fixed n, B tending to infinity.

**Delivers.** Consistency of the simulated trimmed variance for its conditional variance.

**Statement.**
**Theorem 10.11** As $B \rightarrow \infty, \widehat{𝑽} _ {\theta}^{\text {boot,B }, \tau} \underset{p^{\ast}}{\longrightarrow} \widehat{𝑽} _ {\theta}^{\text {boot, } \tau}=\mathop{\mathrm{var}}\nolimits\left[Z _ {n}^{\ast \ast}\right]$.

**Proof.**
We first examine the behavior of $\widehat{𝑽} _ {\theta}^{\text {boot,B }}$ as the number of bootstrap replications $B$ grows to infinity. It is a sample variance of independent bounded random vectors. Thus by the bootstrap WLLN (Theorem 10.2) $\widehat{𝑽} _ {\theta}^{\text {boot, } \mathrm{B}, \tau}$ converges in bootstrap probability to the variance of $Z _ {n}^{\ast \ast}$.

**Note (printed slip).** The paragraph that argues the theorem opens “We first examine the behavior of $\widehat{𝑽} _ {\theta}^{\text{boot,B}}$”, without $\tau$. The estimator meant is the trimmed one, $\widehat{𝑽} _ {\theta}^{\text{boot,B},\tau}$, as in the rest of the paragraph and in the theorem: only the trimmed draws are bounded.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.11`): Read $\mathop{\mathrm{var}}\nolimits[Z _ n^{\ast\ast}]$ as the conditional variance $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau} = \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}]$ at fixed sample size $n \ge 1$ with $B \ge 2$ tending to $\infty$. Strictly speaking, `Theorem 10.2` sends $n \to \infty$ rather than $B \to \infty$; at fixed $n$ and for *every* sample realization $\omega \in \Omega$, the replications $Z _ n^{\ast\ast}(1), \dots, Z _ n^{\ast\ast}(B)$ are conditionally i.i.d. under $ℙ^\ast(\cdot \mid \omega)$ and uniformly bounded ($\Vert Z _ n^{\ast\ast}(b)\Vert \le \tau _ n \lt \infty$), so both $\lbrace Z _ n^{\ast\ast}(b)\rbrace _ {b=1}^B$ and $\lbrace Z _ n^{\ast\ast}(b)Z _ n^{\ast\ast}(b)'\rbrace _ {b=1}^B$ have finite conditional expectations and variances bounded by $\tau _ n^2$ and $\tau _ n^4$. Conditional Chebyshev's inequality (`Result (Chebyshev's Inequality B.38)`) directly gives $ℙ^\ast(\Vert\bar{Z} _ n^{\ast\ast} - 𝔼^\ast[Z _ n^{\ast\ast}]\Vert \gt \epsilon) \le \tau _ n^2 / (B\epsilon^2) \to 0$ and $ℙ^\ast(\Vert\frac{1}{B}\sum _ {b=1}^B Z _ n^{\ast\ast}(b)Z _ n^{\ast\ast}(b)' - 𝔼^\ast[Z _ n^{\ast\ast}Z _ n^{\ast\ast'\prime}]\Vert _ F \gt \epsilon) \le k \tau _ n^4 / (B\epsilon^2) \to 0$ uniformly over $\Omega$ as $B \to \infty$, whence continuous mapping yields $\widehat{𝑽} _ \theta^{\mathrm{boot},B,\tau} = \frac{B}{B-1}\negthinspace\left(\frac{1}{B}\sum _ {b=1}^B \mkern0mu Z _ n^{\ast\ast}(b)Z _ n^{\ast\ast}(b)' - \bar{Z} _ n^{\ast\ast}\mkern0mu \bar{Z} _ n^{\ast\ast\prime}\right) \xrightarrow{p^\ast} \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}]$ at rate $O _ {p^\ast}(B^{-1/2})$.

**Note.** The argument is in the running text on working-copy line 722. Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 724-724; proof lines 722-722; manuscript p. 276.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L1821-L1862)

---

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

---

### Procedure (10.14 choosing a trimming fraction)

**Depends on:** Definition (10.14 trimmed bootstrap variance)

**Statement.**
In practice, it may be difficult to know how to select the trimming sequence $\tau _ {n}$. The rule $\tau _ {n}=O\left(e^{n / 8}\right)$ does not provide practical guidance. Instead, it may be useful to think about trimming in terms of percentages of the bootstrap draws. Thus we can set $\tau _ {n}$ so that a given small percentage $\gamma _ {n}$ is trimmed. For theoretical interpretation we would set $\gamma _ {n} \rightarrow 0$ as $n \rightarrow \infty$. In practice we might set $\gamma _ {n}=1 {\char"25}$.

**Note (addendum).** Mathematical completion: Quantile/winsorized trimming at fraction $\gamma _ n \to 0$ sets the data-dependent threshold $\widehat{\tau} _ n = Q _ {1 - \gamma _ n}^\ast(\Vert Z _ n^\ast\Vert)$; whenever $Z _ n^\ast \xrightarrow{d^\ast} Z \sim \mathrm{N}(0, 𝑽 _ \theta)$ with $𝑽 _ \theta \gt 0$ and $\gamma _ n \to 0$ slowly enough that $\gamma _ n$ exceeds the tail error $\sup _ t \vert ℙ^\ast(\Vert Z _ n^\ast\Vert \gt t) - ℙ(\Vert Z\Vert \gt t)\vert$ (e.g. $\gamma _ n \gg n^{-1/2}$ under third moments, with $\log(1/\gamma _ n) = o(n)$ so $\widehat{\tau} _ n \asymp \sqrt{2 \lambda _ {\max}(𝑽 _ \theta) \log(1/\gamma _ n)} = o(n^{1/2}){}$), Shao and Tu (1995, Section 3.2.3) show $\widehat{\tau} _ n \xrightarrow{p} \infty$ with $\widehat{\tau} _ n = O _ p(\exp(c n^{1/2}))$, whereas fixing a constant $\gamma _ n \equiv \gamma \in (0, 1)$ (such as $1{\char"25}$) yields an inconsistent but bounded-bias asymptotic limit $\mathop{\mathrm{var}}\nolimits(Z \mathbb{1}\lbrace\Vert Z\Vert \le q _ {1-\gamma}(\Vert Z\Vert)\rbrace) \lt 𝑽 _ \theta$.

**Note.** Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 734-734; manuscript p. 276.

**Note (references).** (1) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)

---

### Theorem 10.13

**Depends on:** Definition (10.8 percentile interval), Definition 10.2

**Regime.** Scaled original and bootstrap estimates converge to the same continuous distribution symmetric about zero.

**Delivers.** Asymptotic coverage of the percentile interval equals 1−α.

**Statement.**
**Theorem 10.13** Assume that for some sequence $a _ {n}$

$$
    a _ {n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \xi \qquad (10.18)
$$

and

$$
    a _ {n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.19)
$$

where $\xi$ is continuously distributed and symmetric about zero. Then $ℙ\left[\theta \in C^{\mathrm{pc}}\right] \rightarrow 1-\alpha$ as $n \rightarrow \infty$.

**Proof.**
The proof of Theorem 10.7 is not difficult. The convergence assumption (10.19) implies that the $\alpha^{th}$ quantile of $a _ {n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)$, which is $a _ {n}\left(q _ {\alpha}^{\ast}-\widehat{\theta}\right)$ by quantile equivariance, converges in probability to the $\alpha^{th}$ quantile of $\xi$, which we can denote as $\bar{q} _ {\alpha}$. Thus

$$
    a _ {n}\left(q _ {\alpha}^{\ast}-\widehat{\theta}\right)\underset{p}{\longrightarrow} \bar{q} _ {\alpha} . \qquad (10.20)
$$

Let $H(x)=ℙ[\xi \leq x]$ be the distribution function of $\xi$. The assumption of symmetry implies $H(-x)= 1-H(x)$. Then the percentile interval has coverage

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{pc}}\right] & =ℙ\left[q _ {\alpha / 2}^{\ast} \leq \theta \leq q _ {1-\alpha / 2}^{\ast}\right] \cr
    & =ℙ\left[-a _ {n}\left(q _ {\alpha / 2}^{\ast}-\widehat{\theta}\right) \geq a _ {n}(\widehat{\theta}-\theta) \geq-a _ {n}\left(q _ {1-\alpha / 2}^{\ast}-\widehat{\theta}\right)\right] \cr
    & \rightarrow ℙ\left[-\bar{q} _ {\alpha / 2} \geq \xi \geq-\bar{q} _ {1-\alpha / 2}\right] \cr
    & =H\left(-\bar{q} _ {\alpha / 2}\right)-H\left(-\bar{q} _ {1-\alpha / 2}\right) \cr
    & =H\left(\bar{q} _ {1-\alpha / 2}\right)-H\left(\bar{q} _ {\alpha / 2}\right) \cr
    & =1-\alpha .
    \end{aligned}
$$

The convergence holds by (10.18) and (10.20). The following equality uses the definition of $H$, the next-to-last is the symmetry of $H$, and the final equality is the definition of $\bar{q} _ {\alpha}$. This establishes Theorem 10.13.

**Note (printed slip).** The argument after the theorem opens “The proof of Theorem 10.7 is not difficult”. It is the proof of Theorem 10.13, as its closing sentence (“This establishes Theorem 10.13”) says.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.13`): In addition to continuity and symmetry of the CDF $F _ \xi(x) = ℙ(\xi \le x)$ ($F _ \xi(-x) = 1 - F _ \xi(x)$ for all $x \in ℝ$), quantile convergence requires **$F _ \xi$ to be strictly increasing at its $(\alpha/2)$-th and $(1 - \alpha/2)$-th quantiles** $\xi _ {\alpha/2}$ and $\xi _ {1-\alpha/2}$ (van der Vaart (1998, Lemma 21.2); counterexample: if $F _ \xi$ has a flat plateau where $F _ \xi(x) \equiv 1 - \alpha/2$ on $[1, 2]$, then $a _ n(q _ {1-\alpha/2}^\ast - \widehat{\theta})$ can oscillate between ${1}$ and ${2}$ without converging in probability). Under strict monotonicity at $\xi _ p$ ($p \in \lbrace\alpha/2, 1 - \alpha/2\rbrace$), for every ${\epsilon \gt 0}$ we have $F _ \xi(\xi _ p - \epsilon) \lt p \lt F _ \xi(\xi _ p + \epsilon)$; by (10.19) and continuity of $F _ \xi$, $G _ n^\ast(\xi _ p \pm \epsilon) = ℙ^\ast(a _ n(\widehat{\theta}^\ast - \widehat{\theta}) \le \xi _ p \pm \epsilon) \xrightarrow{p} F _ \xi(\xi _ p \pm \epsilon)$, so $ℙ(G _ n^\ast(\xi _ p - \epsilon) \lt p \lt G _ n^\ast(\xi _ p + \epsilon)) \to 1$, which by definition of the generalized inverse quantile $a _ n(q _ p^\ast - \widehat{\theta}) = G _ n^{\ast-1}(p)$ implies $\vert a _ n(q _ p^\ast - \widehat{\theta}) - \xi _ p\vert \le \epsilon$ w.p.a. ${1}$, i.e. $a _ n(q _ p^\ast - \widehat{\theta}) \xrightarrow{p} \xi _ p$. Next, rewriting the coverage event carefully with $\text{signs—}q _ {\alpha/2}^\ast \le \theta \le q _ {1-\alpha/2}^\ast \iff -a _ n(q _ {1-\alpha/2}^\ast - \widehat{\theta}) \le a _ n(\widehat{\theta} - \theta) \le -a _ n(q _ {\alpha/2}^\ast - \widehat{\theta})$—ordinary Slutsky's theorem applied to (10.18) and the deterministic probability limits $a _ n(q _ p^\ast - \widehat{\theta}) \xrightarrow{p} \xi _ p$, together with continuity of $F _ \xi$, gives $ℙ(\theta \in C^{\mathrm{pc}}) \to F _ \xi(-\xi _ {\alpha/2}) - F _ \xi(-\xi _ {1-\alpha/2})$, and symmetry $-\xi _ {\alpha/2} = \xi _ {1-\alpha/2}$, $-\xi _ {1-\alpha/2} = \xi _ {\alpha/2}$ yields $F _ \xi(\xi _ {1-\alpha/2}) - F _ \xi(\xi _ {\alpha/2}) = (1 - \alpha/2) - \alpha/2 = 1 - \alpha$. If symmetry fails (e.g. $a _ n(\widehat{\theta} - \theta) \xrightarrow{d} \chi _ 1^2 - 1$), Efron's $C^{\mathrm{pc}}$ converges to the *wrong* coverage $F _ \xi(-\xi _ {\alpha/2}) - F _ \xi(-\xi _ {1-\alpha/2}) \neq 1 - \alpha$, whereas Hall's basic percentile interval $[2\widehat{\theta} - q _ {1-\alpha/2}^\ast, 2\widehat{\theta} - q _ {\alpha/2}^\ast]$ still achieves $F _ \xi(\xi _ {1-\alpha/2}) - F _ \xi(\xi _ {\alpha/2}) = 1 - \alpha$.

**Note.** The argument is in the running text on working-copy lines 785–804. Section 10.16 Consistency of the Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 769-781; proof lines 785-804; manuscript p. 278.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1028-L1050)

---

### Result (10.16 finite-sample percentile coverage)

**Depends on:** Definition (10.8 percentile interval), Result (10.8 transformation-respecting percentile interval)

**Regime.** Strictly increasing transformation with symmetric pivotal estimation error and matching bootstrap law.

**Delivers.** Exact percentile interval coverage.

**Statement.**
This calculation shows that under these assumptions the percentile interval has exact coverage $1-\alpha$. The nice thing about this argument is the introduction of the unknown transformation $\psi(u)$ for which the percentile interval automatically adapts. The unpleasant feature is the assumption of symmetry. Similar to the asymptotic argument the calculation strongly relies on the symmetry of the distribution $H(x)$. Without symmetry the coverage will be incorrect.

**Proof.**
Assume that there exists an unknown but strictly increasing transformation $\psi(\theta)$ such that $\psi(\widehat{\theta})- \psi(\theta)$ has a pivotal distribution $H(u)$ (does not vary with $\theta$ ) which is symmetric about zero. For example, if $\widehat{\theta} \sim \mathrm{N}\left(\theta, \sigma^{2}\right)$ we can set $\psi(\theta)=\theta / \sigma$. Alternatively, if $\widehat{\theta}=\exp (\widehat{\mu})$ and $\widehat{\mu} \sim \mathrm{N}\left(\mu, \sigma^{2}\right)$ then we can set $\psi(\theta)= \log (\theta) / \sigma$.

To assess the coverage of the percentile interval, observe that since the distribution $H$ is pivotal the bootstrap distribution $\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})$ also has distribution $H(u)$. Let $\bar{q} _ {\alpha}$ be the $\alpha^{th}$ quantile of the distribution $H$. Since $q _ {\alpha}^{\ast}$ is the $\alpha^{th}$ quantile of the distribution of $\widehat{\theta}^{\ast}$ and $\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})$ is a monotonic transformation of $\widehat{\theta}^{\ast}$, by the quantile equivariance property we deduce that $\bar{q} _ {\alpha}+\psi(\widehat{\theta})=\psi\left(q _ {\alpha}^{\ast}\right)$. The percentile interval has coverage

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{pc}}\right] & =ℙ\left[q _ {\alpha / 2}^{\ast} \leq \theta \leq q _ {1-\alpha / 2}^{\ast}\right] \cr
    & =ℙ\left[\psi\left(q _ {\alpha / 2}^{\ast}\right) \leq \psi(\theta) \leq \psi\left(q _ {1-\alpha / 2}^{\ast}\right)\right] \cr
    & =ℙ\left[\psi(\widehat{\theta})-\psi\left(q _ {\alpha / 2}^{\ast}\right) \geq \psi(\widehat{\theta})-\psi(\theta) \geq \psi(\widehat{\theta})-\psi\left(q _ {1-\alpha / 2}^{\ast}\right)\right] \cr
    & =ℙ\left[-\bar{q} _ {\alpha / 2} \geq \psi(\widehat{\theta})-\psi(\theta) \geq-\bar{q} _ {1-\alpha / 2}\right] \cr
    & =H\left(-\bar{q} _ {\alpha / 2}\right)-H\left(-\bar{q} _ {1-\alpha / 2}\right) \cr
    & =H\left(\bar{q} _ {1-\alpha / 2}\right)-H\left(\bar{q} _ {\alpha / 2}\right) \cr
    & =1-\alpha .
    \end{aligned}
$$

The second equality applies the monotonic transformation $\psi(u)$ to all elements. The fourth uses the relationship $\bar{q} _ {\alpha}+\psi(\widehat{\theta})=\psi\left(q _ {\alpha}^{\ast}\right)$. The fifth uses the defintion of $H$. The sixth uses the symmetry property of $H$, and the final is by the definition of $\bar{q} _ {\alpha}$ as the $\alpha^{th}$ quantile of $H$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.16 finite-sample percentile coverage)`): For Lean 4 formalization, note that the exact finite-sample transfer step $\text{"}\psi(\widehat{\theta}) - \psi(\theta) \sim \xi _ n$ independent of $\theta \implies \psi(\widehat{\theta}^\ast) - \psi(\widehat{\theta}) \mid 𝒳 _ n \sim \xi _ n$" holds **literally at finite $n$** under a **parametric bootstrap** $Y _ 1^\ast, \dots, Y _ n^\ast \stackrel{\mathrm{i.i.d.}}{\sim} F _ {\widehat{\theta}}$ in a parametric model $\lbrace F _ \theta : \theta \in \Theta\rbrace$ (Efron (1982, Section 10.5)), where conditional on $\widehat{\theta} = \vartheta \in \Theta$ the bootstrap draw is an exact sample from $F _ \vartheta$ so $ℒ^\ast(\psi(\widehat{\theta}^\ast) - \psi(\widehat{\theta}) \mid \widehat{\theta} = \vartheta) = ℒ _ \vartheta(\psi(\widehat{\theta}) - \psi(\vartheta)) = \xi _ n$ (assuming $\psi : \Theta \to ℝ$ is a strictly increasing homeomorphism onto $ℝ$ and $\xi _ n$ is continuous and symmetric around ${0}$ with strictly increasing quantiles at $\alpha/2, 1 - \alpha/2$, and $B = \infty$); under the **nonparametric bootstrap** $Y _ i^\ast \stackrel{\mathrm{i.i.d.}}{\sim} F _ n$, the conditional distribution of $\psi(\widehat{\theta}^\ast)$ is discrete with at most $n^n$ atoms so exact equality with a continuous law $\xi _ n$ cannot hold at finite $n$, and the argument instead proves asymptotic validity (and invariance of coverage error across monotone transformations $\psi$) as $n \to \infty$.

**Note.** The argument is in the running text on working-copy lines 810–826. Section 10.16 Consistency of the Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 828-828; proof lines 810-826; manuscript p. 279.

**Note (references).** (1) Efron, Bradley (1982): *The Jackknife, the Bootstrap, and Other Resampling Plans*, Society for Industrial and Applied Mathematics. · [DOI 10.1137/1.9781611970319](https://doi.org/10.1137/1.9781611970319)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L253-L302). Also: [`result_10_16_finite_sample_percentile_coverage_reparam`](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L304-L333)

---

### Definition (10.17 bias-corrected percentile interval)

**Depends on:** Definition (10.8 percentile interval)

**Statement.**
To reduce the bias problem Efron (1982) introduced the **bias-corrected (BC) percentile interval**. The justification is heuristic but there is considerable evidence that the bias-corrected method is an important improvement on the percentile interval.

The construction is based on the assumption is that there is a an unknown but strictly increasing transformation $\psi(\theta)$ and unknown constant $z _ {0}$ such that

$$
    Z=\psi(\widehat{\theta})-\psi(\theta)+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.21)
$$

(The assumption that $Z$ is normal is not critical. It could be replaced by any known symmetric and invertible distribution.) Let $\Phi(x)$ denote the normal distribution function, $\Phi^{-1}(p)$ its quantile function, and $z _ {\alpha}=\Phi^{-1}(\alpha)$ the normal critical values. Then the BC interval can be constructed from the bootstrap estimators $\widehat{\theta} _ {b}^{\ast}$ and bootstrap quantiles $q _ {\alpha}^{\ast}$ as follows. Set

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\widehat{\theta} _ {b}^{\ast} \leq \widehat{\theta}\right\rbrace \qquad (10.22)
$$

and

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

$p^{\ast}$ is a measure of median bias, and $z _ {0}$ is $p^{\ast}$ transformed into normal units. If the bias of $\widehat{\theta}$ is zero then $p^{\ast}=0.5$ and $z _ {0}=0$. If $\widehat{\theta}$ is upwards biased then $p^{\ast}\lt0.5$ and $z _ {0}\lt0$. Conversely if $\widehat{\theta}$ is dowward biased then $p^{\ast}\gt0.5$ and $z _ {0}\gt0$. Define for any $\alpha$ an adjusted version

$$
    x(\alpha)=\Phi\left(z _ {\alpha}+2 z _ {0}\right) . \qquad (10.24)
$$

If $z _ {0}=0$ then $x(\alpha)=\alpha$. If $z _ {0}\gt0$ then $x(\alpha)\gt\alpha$, and conversely when $x(\alpha)\lt0$. The BC interval is

$$
    C^{\mathrm{bc}}=\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right] . \qquad (10.25)
$$

Essentially, rather than going from the 2.5\% to 97.5\% quantile, the BC interval uses adjusted quantiles, with the degree of adjustment depending on the extent of the bias.

**Note (printed slip).** After (10.24) the text prints “If $z _ {0}\gt0$ then $x(\alpha)\gt\alpha$, and conversely when $x(\alpha)\lt0$”. Read “conversely when $z _ {0}\lt0$” (then $x(\alpha)\lt\alpha$); $x(\alpha)$ is a probability and cannot be negative.

**Note (addendum).** Mathematical completion: Well-posedness of (10.23)–(10.25) in finite samples requires $0 \lt p^\ast \lt 1$ so $z _ 0^\ast = \Phi^{-1}(p^\ast) \in ℝ$ is finite (if $p^\ast = 0$ or $p^\ast = 1$, i.e. all $B$ bootstrap draws lie strictly on one side of $\widehat{\theta}$, $z _ 0^\ast = \pm\infty$ and $x(\alpha) \in \lbrace0, 1\rbrace$, degenerating the interval to sample extrema; under `Theorem 10.13` with $F _ \xi(0) \in (0, 1)$, $p^\ast \xrightarrow{p^\ast} F _ \xi(0) \in (0, 1)$ as $n, B \to \infty$, so $0 \lt p^\ast \lt 1$ holds with probability approaching ${1}$). Notice also a minor typo in the prose after (10.24): "conversely when $x(\alpha) \lt 0$" should read "conversely when $z _ 0 \lt 0$" (since $x(\alpha) = \Phi(z _ \alpha + 2z _ 0) \in (0, 1)$ is always positive, and $z _ 0 \lt 0 \implies x(\alpha) \lt \alpha$).

**Note.** Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 838-870; manuscript p. 279-280.

**Note (references).** (1) Efron, Bradley (1982): *The Jackknife, the Bootstrap, and Other Resampling Plans*, Society for Industrial and Applied Mathematics. · [DOI 10.1137/1.9781611970319](https://doi.org/10.1137/1.9781611970319)

---

### Result (10.17 exact BC coverage)

**Depends on:** Definition (10.17 bias-corrected percentile interval)

**Regime.** Increasing transformation with the normal location shift in (10.21), ideal bootstrap quantiles.

**Delivers.** Exact coverage of the bias-corrected percentile interval.

**Statement.**
This shows that the BC interval (10.25) has exact coverage under the assumption (10.21).

**Referenced equations:**

$$
    C^{\mathrm{bc}}=\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right] . \qquad (10.25)
$$

$$
    Z=\psi(\widehat{\theta})-\psi(\theta)+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.21)
$$

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

**Proof.**
The construction of the BC interval is not intuitive. We now show that assumption (10.21) implies that the BC interval has exact coverage. (10.21) implies that

$$
    ℙ\left[\psi(\widehat{\theta})-\psi(\theta)+z _ {0} \leq x\right]=\Phi(x) .
$$

Since the distribution is pivotal the result carries over to the bootstrap distribution

$$
    ℙ^{\ast}\left[\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})+z _ {0} \leq x\right]=\Phi(x) . \qquad (10.26)
$$

Evaluating (10.26) at $x=z _ {0}$ we find $ℙ^{\ast}\left[\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta}) \leq 0\right]=\Phi\left(z _ {0}\right)$ which implies $ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \widehat{\theta}\right]=\Phi\left(z _ {0}\right)$. Inverting, we obtain

$$
    z _ {0}=\Phi^{-1}\left(ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \widehat{\theta}\right]\right) \qquad (10.27)
$$

which is the probability limit of (10.23) as $B \rightarrow \infty$. Thus the unknown $z _ {0}$ is recoved by (10.23), and we can treat $z _ {0}$ as if it were known.

From (10.26) we deduce that

$$
    \begin{aligned}
    x(\alpha) & =\Phi\left(z _ {\alpha}+2 z _ {0}\right) \cr
    & \left.=ℙ^{\ast}\left[\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta}) \leq z _ {\alpha}+z _ {0}\right)\right] \cr
    & =ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha}\right)\right] .
    \end{aligned}
$$

This equation shows that $\psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha}\right)$ equals the $x(\alpha)^{th}$ bootstrap quantile. That is, $q _ {x(\alpha)}^{\ast}= \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha}\right)$. Hence we can write (10.25) as

$$
    C^{\mathrm{bc}}=\left[\psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha / 2}\right), \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {1-\alpha / 2}\right)\right] .
$$

It has coverage probability

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{bc}}\right] & =ℙ\left[\psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {\alpha / 2}\right) \leq \theta \leq \psi^{-1}\left(\psi(\widehat{\theta})+z _ {0}+z _ {1-\alpha / 2}\right)\right] \cr
    & =ℙ\left[\psi(\widehat{\theta})+z _ {0}+z _ {\alpha / 2} \leq \psi(\theta) \leq \psi(\widehat{\theta})+z _ {0}+z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[-z _ {\alpha / 2} \geq \psi(\widehat{\theta})-\psi(\theta)+z _ {0} \geq-z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[z _ {1-\alpha / 2} \geq Z \geq z _ {\alpha / 2}\right] \cr
    & =\Phi\left(z _ {1-\alpha / 2}\right)-\Phi\left(z _ {\alpha / 2}\right) \cr
    & =1-\alpha .
    \end{aligned}
$$

The second equality applies the transformation $\psi(\theta)$. The fourth equality uses the model (10.21) and the fact $z _ {\alpha}=-z _ {1-\alpha}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.17 exact BC coverage)`): Just as in `Result (10.16 finite-sample percentile coverage)`, exact finite-sample validity of (10.26) requires: (i) a **parametric bootstrap** $Y _ i^\ast \stackrel{\mathrm{i.i.d.}}{\sim} F _ {\widehat{\theta}}$ in a family $\lbrace F _ \theta : \theta \in \Theta\rbrace$ where $\psi(\widehat{\theta}) - \psi(\theta) + z _ 0 \sim \mathrm{N}(0, 1)$ holds identically for every $\theta \in \Theta$ (Efron (1982, Section 10.7)), whereas under the discrete nonparametric bootstrap (10.26) holds up to Edgeworth error as $n \to \infty$; (ii) $\psi : \Theta \to ℝ$ is a strictly increasing bijection onto all of $ℝ$ (surjectivity onto $ℝ$ is required in lines 902–905 so $\psi^{-1}(\psi(\widehat{\theta}) + z _ 0 + z _ \alpha)$ is well-defined for every $\widehat{\theta} \in \Theta$ and $\alpha \in (0, 1)$!); and (iii) evaluation in the ideal bootstrap limit $B = \infty$ so $p^\ast = ℙ^\ast(\widehat{\theta}^\ast \le \widehat{\theta}) = \Phi(z _ 0)$ exactly (for finite $B$, $\Phi^{-1}(p^\ast) - z _ 0 = O _ {p^\ast}(B^{-1/2})$ by the delta method on `Procedure (10.6 nonparametric bootstrap)`).

**Note.** The argument is in the running text on working-copy lines 872–921. Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 922-922; proof lines 872-921; manuscript p. 281.

**Note (references).** (1) Efron, Bradley (1982): *The Jackknife, the Bootstrap, and Other Resampling Plans*, Society for Industrial and Applied Mathematics. · [DOI 10.1137/1.9781611970319](https://doi.org/10.1137/1.9781611970319)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L452-L473)

---

[Previous part](part_03.md) · [Next part](part_05.md)
