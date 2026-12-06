[Econometrics: records](../README.md) / [`ch10`](README.md)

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
