[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.6 observation inclusion probability)

**Depends on:** Procedure (10.6 nonparametric bootstrap)

**Regime.** Independent draws with replacement, n observations and n draws.

**Delivers.** Inclusion probability 1−(1−1/n)ⁿ and its limit 1−exp(−1).

**Statement.**
We can also ask the question "What is the probability that an individual observation will appear at least once in the bootstrap sample?" The answer is

$$
    \begin{aligned}
    ℙ[\text { Observation in Bootstrap Sample }] & =1-\left(1-\frac{1}{n}\right)^{n}  \qquad (10.6)\cr
    & \rightarrow 1-e^{-1} \simeq 0.632 .
    \end{aligned}
$$

The limit holds as $n \rightarrow \infty$. The approximation 0.632 is excellent even for small $n$. For example, when $n=20$ the probability (10.6) is 0.641. These calculations show that an individual observation is in the bootstrap sample with probability near 2/3.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.6 observation inclusion probability)`): Fix an index $j \in \lbrace1, \dots, n\rbrace$ (referring to a specific sample slot $j$, or to the value $Y _ j$ under the implicit assumption that $Y _ 1, \dots, Y _ n$ are distinct; if $Y _ j$ ties with $m - 1 \ge 1$ other sample observations, the probability that the *value* $Y _ j$ appears in the bootstrap sample is $1 - (1 - m/n)^n \to 1 - e^{-m} \gt 1 - e^{-1}$). Under conditional i.i.d. uniform index sampling $I _ 1^\ast, \dots, I _ n^\ast \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, n\rbrace)$, the count $N _ j^\ast = \sum _ {i=1}^n \mathbb{1}\lbrace I _ i^\ast = j\rbrace$ follows $\mathop{\mathrm{Binomial}}\nolimits(n, 1/n)$, so the complementary event $\lbrace N _ j^\ast = 0\rbrace = \bigcap _ {i=1}^n \lbrace I _ i^\ast \neq j\rbrace$ has exact conditional probability $ℙ^\ast(N _ j^\ast = 0) = \prod _ {i=1}^n ℙ^\ast(I _ i^\ast \neq j) = \left(1 - \frac{1}{n}\right)^n = \left(\frac{n-1}{n}\right)^n$, giving $ℙ^\ast(N _ j^\ast \ge 1) = 1 - \left(\frac{n-1}{n}\right)^n$ as claimed in (10.6). Taking logarithms for $n \ge 2$ and Taylor-expanding $\log(1 - u) = -u - \sum _ {k=2}^\infty \frac{u^k}{k}$ at $u = 1/n \in (0, 1)$ gives $n \log\negthinspace\left(1 - \frac{1}{n}\right) = -1 - \frac{1}{2n} - O(n^{-2}) \to -1$ as $n \to \infty$; continuity of $\exp(\cdot)$ yields $\lim _ {n \to \infty}\left(1 - \frac{1}{n}\right)^n = e^{-1}$ (moreover $(1 - 1/n)^n$ increases strictly to $e^{-1}$), whence $\lim _ {n \to \infty}\negthinspace\left[1 - \left(\frac{n-1}{n}\right)^n\right] = 1 - e^{-1} \approx 0.63212056$, and more generally $N _ j^\ast \xrightarrow{d} \mathop{\mathrm{Poisson}}\nolimits(1)$ with $ℙ^\ast(N _ j^\ast = k) = \binom{n}{k} n^{-k}(1 - 1/n)^{n-k} \to e^{-1}/k!$ for each $k \in ℕ$.

**Note.** Section 10.6 The Bootstrap Algorithm. Source passage: Ch_10/Ch_10.md, lines 289-298; manuscript p. 264.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6744-L6814)
