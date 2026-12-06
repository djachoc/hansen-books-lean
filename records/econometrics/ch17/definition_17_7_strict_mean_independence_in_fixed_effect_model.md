[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.7 strict mean independence in fixed effect model)

**Depends on:** Assumption 17.1, Definition 17.1

**Statement.**
Strict exogeneity is a strong projection condition, meaning that if $X _ {i s}$ for any $s \neq t$ is added to (17.15) it will have a zero coefficient. Strict exogeneity is a projection analog of strict mean independence

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

(17.18) implies (17.17) but not conversely. While (17.17) is sufficient for identification and asymptotic theory we will also use the stronger condition (17.18) for finite sample analysis.

While (17.17) and (17.18) are strong assumptions they are much weaker than (17.2) or Assumption 17.1, which require that the individual effect $u _ {i}$ is also strictly mean independent. In contrast, (17.17) and (17.18) make no assumptions about $u _ {i}$.

Strict exogeneity (17.17) is typically inappropriate in dynamic models. In Section 17.41 we discuss estimation under the weaker assumption of predetermined regressors.

**Referenced equations:**

$$
    𝔼\left[e _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.2)
$$

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} \qquad (17.15)
$$

$$
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0 \qquad (17.17)
$$

**Note (addendum).** Mathematical completion: (1) *Implication and strictness*: Assuming $𝔼\Vert X _ {is}\varepsilon _ {it}\Vert \lt \infty$ (and $𝔼\vert\varepsilon _ {it}\vert \lt \infty$) for all $s, t \in \lbrace1, \dots, T\rbrace$, (17.18) $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ implies $𝔼[X _ {is}\varepsilon _ {it}] = 𝔼[X _ {is}𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}]] = 0$ ((17.17)) by `Theorem 2.3`. To see that the converse fails, take i.i.d. units with $T = 2$, $X _ {i1} \sim \mathrm{N}(0, 1)$, $X _ {i2} = X _ {i1}^{2} - 1$, $\varepsilon _ {i1} = X _ {i1}^{3} - 3X _ {i1}$, and $\varepsilon _ {i2} = 0$: using odd/Gaussian moments $𝔼[X _ {i1}^{2m+1}] = 0$ and $𝔼[X _ {i1}^{4}] = 3$, we have $𝔼[X _ {i1}\varepsilon _ {i1}] = 𝔼[X _ {i1}^{4} - 3X _ {i1}^{2}] = 0$ and $𝔼[X _ {i2}\varepsilon _ {i1}] = 𝔼[(X _ {i1}^{2} - 1)(X _ {i1}^{3} - 3X _ {i1})] = 0$, so (17.17) holds for all $s, t \in \lbrace1, 2\rbrace$, yet $𝔼[\varepsilon _ {i1} \mid 𝑿 _ {i}] = X _ {i1}^{3} - 3X _ {i1} \ne 0$ violates (17.18) and breaks finite-sample conditional unbiasedness $𝔼[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿] = \beta$. (2) *Conditioning on* $(𝑿 _ {i}, u _ {i})$: In structural causal and nonlinear panel models (Wooldridge (2010, Chapter 10); Wooldridge (2019, Eq. 2.2)), strict exogeneity is strengthened to $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, u _ {i}] = 0$, which implies (17.18) by `Theorem 2.2` ($𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 𝔼[𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, u _ {i}] \mid 𝑿 _ {i}] = 0$) while still leaving the conditional law of $u _ {i}$ given $𝑿 _ {i}$ completely unrestricted.

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 365-375; manuscript p. 609.

**Note (references).** (1) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010) (2) Wooldridge, Jeffrey M. (2010): *Econometric Analysis of Cross Section and Panel Data*, Second Edition, MIT Press. · [ISBN 978-0-262-23258-6](https://mitpress.mit.edu/9780262232586/econometric-analysis-of-cross-section-and-panel-data/)
