[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Result (8.4 moments of the scaled sample mean)

**Depends on:** Definition (8.3 centered and scaled sample mean), Result (6.17 third through sixth moments), Result (6.17 odd and even higher moments)

**Regime.** Sample mean of observations with finite moment of the order considered and variance σ².

**Delivers.** Convergence of the scaled sample mean’s moments to the corresponding normal moments.

**Statement.**
Indeed, if $X$ has a finite $r^{t h}$ moment, then $𝔼\left[Z _ {n}^{r}\right]$ converges to $𝔼\left[Z^{r}\right]$ where $Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$.

**Proof.**
Consider the moments of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$. We know that the mean is 0 and variance is $\sigma^{2}$. In Section 6.17 we calculated the exact finite sample moments of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$. Let's look at the $3^{r d}$ and $4^{t h}$ moments and calculate their limits as $n \rightarrow \infty$. They are

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{3}\right]=\kappa _ {3} / n^{1 / 2} \rightarrow 0 \cr
    & 𝔼\left[Z _ {n}^{4}\right]=\kappa _ {4} / n+3 \sigma^{4} \rightarrow 3 \sigma^{4} .
    \end{aligned}
$$

The limits are the $3^{r d}$ and $4^{t h}$ moments of the $\mathrm{N}\left(0, \sigma^{2}\right)$ distribution! (See Section 5.3.) Thus as the sample size increases these moments converge to those of the normal distribution.

Now let's look at the $5^{t h}$ and $6^{t h}$ moments. They are

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2} \rightarrow 0 \cr
    & 𝔼\left[Z _ {n}^{6}\right]=\kappa _ {6} / n^{2}+\left(15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}\right) / n+15 \sigma _ {2}^{6} \rightarrow 15 \sigma _ {2}^{6} .
    \end{aligned}
$$

These limits are also the $5^{t h}$ and $6^{t h}$ moments of $\mathrm{N}\left(0, \sigma^{2}\right)$.

**Note (printed slip).** The fifth-moment formula is printed with a minus sign, $𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}$. The sign should be plus: a mean-zero variable has fifth moment $\kappa _ {5}+10 \kappa _ {3} \kappa _ {2}$ in terms of its cumulants, which for $Z _ {n}$ gives $\kappa _ {5} / n^{3 / 2}+10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}$. Section 6.17 prints the same minus sign. The limit 0 is not affected.

**Note (printed slip).** The sixth-moment formula prints $15 \sigma _ {2}^{6}$ twice, as its last term and as its limit. Read $15 \sigma^{6}$: Section 6.17 writes this term as $15 \kappa _ {2}^{3}$ with $\kappa _ {2}=\sigma^{2}$, and $15 \sigma^{6}$ is the sixth moment of $\mathrm{N}\left(0, \sigma^{2}\right)$.

**Note (addendum).** Mathematical completion (omitted proof for arbitrary integer order $r \ge 1$): Assume $X _ 1, \dots, X _ n$ are i.i.d. with $𝔼\vert X\vert^r \lt \infty$ for an integer $r \ge 1$ (and $𝔼[X^2] \lt \infty$ when $r = 1$ so $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X]$ is defined; for $r \ge 2$, Lyapunov's inequality in `Theorem 2.11` implies $𝔼[X^2] \lt \infty$ automatically). Without assuming a finite MGF, set $Y _ i = X _ i - \mu$, so $Y _ 1, \dots, Y _ n$ are i.i.d. with $𝔼[Y _ 1] = 0$ and $𝔼\vert Y _ 1\vert^r \lt \infty$ by Minkowski's inequality (`Theorem 4.16`). Grouping tuples $(i _ 1, \dots, i _ r) \in \lbrace1, \dots, n\rbrace^r$ in $Z _ n^r = n^{-r/2}\sum _ {i _ 1, \dots, i _ r} Y _ {i _ 1}\cdots Y _ {i _ r}$ by the set partition $\pi$ of $\lbrace1, \dots, r\rbrace$ induced by index equality ($s \sim t \iff i _ s = i _ t$), there are $(n) _ {\vert\pi\vert} := n(n-1)\cdots(n - \vert\pi\vert + 1)$ tuples for a partition $\pi$ with $\vert\pi\vert$ blocks, and mutual independence gives $𝔼[Z _ n^r] = \sum _ {\pi} n^{-r/2}(n) _ {\vert\pi\vert}\prod _ {B \in \pi}𝔼[Y _ 1^{\vert B\vert}]$. Any partition containing a singleton block ($\vert B\vert = 1$) vanishes since $𝔼[Y _ 1] = 0$. Every surviving partition satisfies $\vert B\vert \ge 2$ for all $B \in \pi$, whence $2\vert\pi\vert \le \sum _ {B \in \pi}\vert B\vert = r$, i.e., $\vert\pi\vert \le \lfloor r/2 \rfloor$. Because $n^{-r/2}(n) _ m = n^{m - r/2}(1 + O(n^{-1})) \to 0$ whenever $m \lt r/2$, if $r$ is odd then every surviving term has $\vert\pi\vert \le (r - 1)/2 \lt r/2$, so $𝔼[Z _ n^r] \to 0 = 𝔼[Z^r]$. If $r = 2m$ is even, $\vert\pi\vert = m$ holds if and only if $\vert B\vert = 2$ for every $B \in \pi$; there are $(2m)!/(2^m m!) = (2m - 1)!!$ such pair partitions, each contributing $n^{-m}(n) _ m \sigma^{2m} \to \sigma^{2m}$, while all partitions with $\vert\pi\vert \lt m$ contribute $O(n^{-1})$, yielding $𝔼[Z _ n^{2m}] \to (2m - 1)!!\sigma^{2m} = 𝔼[Z^{2m}]$ for $Z \sim \mathrm{N}(0, \sigma^2)$ (`Theorem 5.6`). (Note on Section 8.4's closing remark: while convergence of finitely many moments—or of all moments toward a moment-indeterminate law such as the lognormal—does not imply convergence in distribution, $\mathrm{N}(0, \sigma^2)$ is uniquely determined by its moments, so convergence $𝔼[Z _ n^r] \to 𝔼[Z^r]$ for all $r \in ℕ$ does imply $Z _ n \xrightarrow{d} Z$ by the method-of-moments theorem in van der Vaart (1998, Theorem 2.22) and van der Vaart (1998, Example 2.23), albeit under the much stronger hypothesis that $𝔼\vert X\vert^r \lt \infty$ for every $r \in ℕ$.)

**Note.** Section 8.4 works out orders three through six before stating the general claim. It gives no separate argument here for arbitrary order and refers to Section 6.17 for the finite-sample moments. The symbols κⱼ denote cumulants, with the finite-sample formulas taken from Section 6.17. Section 8.4 A Moment Investigation. Source passage: Ch_08/Ch_08.md, lines 61-61; proof lines 39-59; manuscript p. 166.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L277-L624). Also: [`result_8_4_moments_scaled_sample_mean_max`](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L626-L642)
