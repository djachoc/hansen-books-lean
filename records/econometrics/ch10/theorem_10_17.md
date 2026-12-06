[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.17

**Depends on:** Definition (10.19 bootstrap t-ratio), Procedure (10.21 bootstrap t-test), hansen_2022_probabilitystatistics :: Theorem 9.11, hansen_2022_probabilitystatistics :: Theorem 9.12

**Regime.** i.i.d. smooth-function studentized statistic; inherited: Theorem 9.11 of the companion volume.

**Delivers.** Higher-order accuracy of the bootstrap critical value and of the null rejection probabilities of the asymptotic and bootstrap two-sided t-tests.

**Statement.**
**Theorem 10.17** Under the assumptions of Theorem 9.11 of *Probability and Statistics for Economists*,

$$
    q _ {1-\alpha}^{\ast}=\bar{z} _ {1-\alpha}+o _ {p}\left(n^{-1}\right)
$$

where $\bar{z} _ {\alpha}=\Phi^{-1}((1+\alpha) / 2)$ is the $\alpha^{th}$ quantile of $\vert Z\vert$. The asymptotic test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt\bar{z} _ {1-\alpha}$ " has accuracy

$$
    ℙ\left[\vert T\vert\gt\bar{z} _ {1-\alpha} \mid ℍ _ {0}\right]=1-\alpha+O\left(n^{-1}\right)
$$

and the bootstrap test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt q _ {1-\alpha}^{\ast}$ " has accuracy

$$
    ℙ\left[\vert T\vert\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right]=1-\alpha+o\left(n^{-1}\right) .
$$

**Proof.**
The reasoning is as follows. We have shown that the Edgeworth expansion for the absolute t-ratio takes the form

$$
    ℙ[\vert T\vert \leq x]=2 \Phi(x)-1+n^{-1} 2 p _ {2}(x)+o\left(n^{-1}\right) .
$$

This means the asymptotic test has accuracy of order $O\left(n^{-1}\right)$.

Given the Edgeworth expansion, the Cornish-Fisher expansion for the $\alpha^{th}$ quantile $q _ {\alpha}$ of the distribution of $\vert T\vert$ takes the form

$$
    q _ {\alpha}=\bar{z} _ {\alpha}+n^{-1} p _ {21}\left(\bar{z} _ {\alpha}\right)+o\left(n^{-1}\right) .
$$

The bootstrap quantile $q _ {\alpha}^{\ast}$ has the Cornish-Fisher expansion

$$
    \begin{aligned}
    q _ {\alpha}^{\ast} & =\bar{z} _ {\alpha}+n^{-1} p _ {21}^{\ast}\left(\bar{z} _ {\alpha}\right)+o\left(n^{-1}\right) \cr
    & =\bar{z} _ {\alpha}+n^{-1} p _ {21}\left(\bar{z} _ {\alpha}\right)+o _ {p}\left(n^{-1}\right) \cr
    & =q _ {\alpha}+o _ {p}\left(n^{-1}\right)
    \end{aligned}
$$

where $p _ {21}^{\ast}(x)$ is the same as $p _ {21}(x)$ except that the population moments are replaced by the corresponding sample moments. The bootstrap test has rejection probability, using the Edgeworth expansion Delta method (Theorem 11.12 of of *Probability and Statistics for Economists*)

$$
    \begin{aligned}
    ℙ\left[\vert T\vert\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right] & =ℙ\left[\vert T\vert+\left(q _ {1-\alpha}-q _ {1-\alpha}^{\ast}\right)\gt q _ {1-\alpha}\right] \cr
    & =ℙ\left[\vert T\vert\gt q _ {1-\alpha}\right]+o\left(n^{-1}\right) \cr
    & =1-\alpha+o\left(n^{-1}\right)
    \end{aligned}
$$

as claimed.

**Note (printed slip).** The two accuracy displays of the theorem print the null rejection probabilities as $1-\alpha+O\left(n^{-1}\right)$ and $1-\alpha+o\left(n^{-1}\right)$, and the last line of the argument prints $1-\alpha+o\left(n^{-1}\right)$. Each is the probability that $\vert T\vert$ exceeds a $(1-\alpha)$ quantile, whose leading term is $\alpha$, as in Theorem 10.16: read $\alpha+O\left(n^{-1}\right)$ and $\alpha+o\left(n^{-1}\right)$.

**Note (printed slip).** The argument cites “the Edgeworth expansion Delta method (Theorem 11.12 of Probability and Statistics for Economists)”, while Section 10.20 cites the same result as Theorem 9.12. In the companion manuscript of *Probability and Statistics for Economists* used here, the Delta Method for Edgeworth expansions is Theorem 9.13, in Chapter 9; the numbers printed in this chapter may follow another version of that book.

**Note (addendum).** The first display of the theorem prints $q _ {1-\alpha}^{\ast}=\bar{z} _ {1-\alpha}+o _ {p}\left(n^{-1}\right)$. The argument that follows gives $q _ {\alpha}^{\ast}=\bar{z} _ {\alpha}+n^{-1} p _ {21}\left(\bar{z} _ {\alpha}\right)+o _ {p}\left(n^{-1}\right)=q _ {\alpha}+o _ {p}\left(n^{-1}\right)$, where $q _ {\alpha}$ is the exact quantile of $\vert T\vert$. So the bootstrap critical value is within $o _ {p}\left(n^{-1}\right)$ of the exact quantile $q _ {1-\alpha}$, but only within $O _ {p}\left(n^{-1}\right)$ of the normal quantile $\bar{z} _ {1-\alpha}$. Were it within $o _ {p}\left(n^{-1}\right)$ of $\bar{z} _ {1-\alpha}$, the bootstrap and asymptotic tests would have the same accuracy and there would be no refinement.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.17`): In addition to repairing the three printed slips already flagged in the notes (null rejection probabilities $\alpha + O(n^{-1})$ and $\alpha + o(n^{-1})$ rather than $1 - \alpha + \dots$, companion-book reference `hansen_2022_probabilitystatistics :: Theorem 9.13` rather than Hansen (2022, printed Theorem 11.12), and $\bar{q} _ {1-\alpha}^\ast = \bar{z} _ {1-\alpha} + O _ p(n^{-1}){}$), adjoin $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$, $B = \infty$ (or $B _ n / n^2 \to \infty$ for the two-sided test), and **Cramér's condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ (Hall (1992, Section 3.6 and Theorem 5.2)). For part 1 (one-sided test under $𝔼[\Vert h(Y _ 1)\Vert^6] \lt \infty$ and $g \in C^3$ near $\mu$), $ℙ(T \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) = 1 - ℙ(T \le q _ {1-\alpha}^\ast \mid ℍ _ 0) = 1 - (1 - \alpha + o(n^{-1/2})) = \alpha + o(n^{-1/2})$ directly by `Theorem 10.15` (and $\alpha + O(n^{-1})$ under 8th moments). For part 2 (symmetric two-sided test $\vert T\vert \gt \bar{q} _ {1-\alpha}^\ast$ under $𝔼[\Vert h(Y _ 1)\Vert^8] \lt \infty$ and $g \in C^4$ near $\mu$), `hansen_2022_probabilitystatistics :: Theorem 9.12` gives $ℙ(T \le x \mid ℍ _ 0) = \Phi(x) + n^{-1/2} p _ 1(x)\phi(x) + n^{-1} p _ 2(x)\phi(x) + o(n^{-1})$ uniformly in $x$, where $p _ 1(-x) = p _ 1(x)$ is even and $p _ 2(-x) = -p _ 2(x)$ is odd; hence for $x \gt 0$, $ℙ(\vert T\vert \le x \mid ℍ _ 0) = ℙ(T \le x) - ℙ(T \lt -x) = 2\Phi(x) - 1 + 2 n^{-1} p _ 2(x)\phi(x) + o(n^{-1})$, with the $n^{-1/2}$ term cancelling identically! By Hall (1992, Theorem 5.1 and Section 3.6), conditional on $𝒳 _ n$, $ℙ^\ast(\vert T^\ast\vert \le x) = 2\Phi(x) - 1 + 2 n^{-1} p _ 2^\ast(x)\phi(x) + o _ p(n^{-1})$, so Cornish–Fisher inversion (Hall (1992, eqs. 3.55–3.58)) gives $\bar{q} _ {1-\alpha} = \bar{z} _ {1-\alpha} - n^{-1} p _ 2(\bar{z} _ {1-\alpha}) + o(n^{-1})$ and $\bar{q} _ {1-\alpha}^\ast = \bar{z} _ {1-\alpha} - n^{-1} p _ 2^\ast(\bar{z} _ {1-\alpha}) + o _ p(n^{-1})$ where $\bar{z} _ {1-\alpha} = z _ {1-\alpha/2}$. Because $p _ 2^\ast(\bar{z} _ {1-\alpha}) - p _ 2(\bar{z} _ {1-\alpha}) = O _ p(n^{-1/2})$ enters multiplied by $n^{-1}$ (not $n^{-1/2}$!), we obtain $\Delta _ n = \bar{q} _ {1-\alpha}^\ast - \bar{q} _ {1-\alpha} = o _ p(n^{-1})$; assuming in addition the moderate-deviation tail $ℙ(\vert\Delta _ n\vert \gt n^{-1}\epsilon) = o(n^{-1})$, `hansen_2022_probabilitystatistics :: Theorem 9.13` at rate $a _ n = n$ yields $ℙ(\vert T\vert \gt \bar{q} _ {1-\alpha}^\ast \mid ℍ _ 0) = \alpha + o(n^{-1})$.

**Note.** The argument is in the running text on working-copy lines 1223–1257. Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1203-1219; proof lines 1223-1257; manuscript p. 288.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L896-L1075). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions. Also: [`theorem_10_17_of_tail`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1606-L1670), [`theorem_10_17_quantiles`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1077-L1215)
