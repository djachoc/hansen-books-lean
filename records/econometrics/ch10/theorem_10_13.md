[Econometrics: records](../README.md) / [`ch10`](README.md)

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
