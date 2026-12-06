[Econometrics: records](../README.md) / [`ch18`](README.md)

### Theorem 18.1

**Depends on:** Definition (18.2 difference-in-difference model with controls), Definition (18.3 two-way within-transformed regressor vector), Theorem 2.12

**Regime.** panel (i = 1..N, t = 1..T, cross-unit sampling scheme not stated); additive linear two-way fixed-effects potential-outcomes equation; E[ddot_Z\_{it} ddot_Z\_{it}'] > 0; E[X\_{it} varepsilon\_{is}] = 0 for all t, s; D\_{it} independent of varepsilon\_{is} conditional on (X\_{i1}, ..., X\_{iT}) for all t, s

**Delivers.** identification of coefficient theta in (18.5) as the average causal effect of D on Y conditional on X

**Statement.**
Theorem 18.1 Suppose the following conditions hold:

1. $Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+\varepsilon _ {i t}$.
2. $𝔼\left[\ddot{Z} _ {i t} \ddot{Z} _ {i t}^{\prime}\right]\gt0$.
3. $𝔼\left[X _ {i t} \varepsilon _ {i s}\right]=0$ for all $t$ and $s$.
4. Conditional on $X _ {i 1}, X _ {i 2}, \ldots, X _ {i T}$ the random variables $D _ {i t}$ and $\varepsilon _ {i s}$ are statistically independent for all $t$ and $s$.

Then the coefficient $\theta$ in (18.5) equals the average causal effect for $D$ on $Y$ conditional on $X$.

**Referenced equations:**

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.5)
$$

$$
    \ddot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}-\widetilde{Y} _ {t}+\bar{Y} \qquad (17.65)
$$

**Proof.**
To show Theorem 18.1 apply the two-way within transformation (17.65) to (18.5). We obtain

$$
    \ddot{Y} _ {i t}=\theta \ddot{D} _ {i t}+\ddot{X} _ {i t}^{\prime} \beta+\ddot{\varepsilon} _ {i t} .
$$

Under Condition 2 the projection coefficients $(\theta, \beta)$ are uniquely defined and under Conditions 3 and 4 they equal the linear regression coefficients. Thus $\theta$ is the regression derivative with respect to $D$. Condition 4 implies that conditional on $\ddot{X} _ {i t}$ the random variables $\ddot{D} _ {i t}$ and $\ddot{\varepsilon} _ {i s}$ are statistically independent. Theorem 2.12 shows that the regression derivative $\theta$ equals the average causal effect as stated.

**Note (addendum).** The proof claims that Conditions 3 and 4 make (${\theta, \beta}$) the linear regression coefficients of $\ddot{Y} _ {i t}$ on ($\ddot{D} _ {i t}, \ddot{X} _ {i t}$) and that Condition 4 implies statistical independence of $\ddot{D} _ {i t}$ and $\ddot{\varepsilon} _ {i s}$ conditional on $\ddot{X} _ {i t}$. Neither step follows as stated: zero covariance $𝔼[X _ {i t}\varepsilon _ {i s}] = 0$ in Condition 3 does not imply $𝔼[\ddot{D} _ {i t}\ddot{\varepsilon} _ {i t}] = 0$ when both $D _ {i t}$ and $\varepsilon _ {i s}$ depend nonlinearly on ($X _ {i 1}, \ldots, X _ {i T}$), and independence conditional on the full sequence ($X _ {i 1}, \ldots, X _ {i T}$) does not imply independence conditional on the demeaned regressor $\ddot{X} _ {i t}$ alone.

**Note (addendum).** Mathematical completion (valid proof of Theorem 18.1): (1) *Repaired `Mathlib`-ready hypotheses*: Assume a balanced panel with $N \ge 2, T \ge 2$, finite second moments $𝔼[\Vert Z _ {it}\Vert^{2}] \lt \infty$ and $𝔼[\varepsilon _ {it}^{2}] \lt \infty$ for $Z _ {it} = (D _ {it}, X _ {it}^{\prime})^{\prime}$, No Bad Controls $X _ {i t}(1) = X _ {i t}(0) = X _ {i t}$ in the structural potential-outcomes equation $Y _ {it}(d) = \theta d + X _ {it}^{\prime}\beta + u _ {i} + v _ {t} + \varepsilon _ {it}$, mutual independence of $\lbrace(D _ {i1}, \dots, D _ {iT}, X _ {i1}, \dots, X _ {iT}, \varepsilon _ {i1}, \dots, \varepsilon _ {iT})\rbrace _ {i=1}^{N}$ across units $i$, nonsingularity $𝑸 _ {\mathrm{TW}} := (NT)^{-1}\sum _ {i=1}^{N}\sum _ {t=1}^{T}𝔼[\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime}] \gt 0$ (which reduces to Condition 2 under identical distribution across $(i, t){}$), Condition 4 ($D _ {it} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \varepsilon _ {is} \mid X _ {i}$ for all $t, s$, where $X _ {i} := (X _ {i1}, \dots, X _ {iT}){}$), and *strict conditional mean exogeneity* $𝔼[\varepsilon _ {is} \mid X _ {i}] = 0$ a.s. for all $s \in \lbrace1, \dots, T\rbrace$ in place of Condition 3. (2) *Counterexample to literal Conditions 1–4*: Take i.i.d. units with $T = 2$, $X _ {i1} \sim \mathrm{N}(0, 1)$, $X _ {i2} = 0$, $\varepsilon _ {i1} = X _ {i1}^{2} - 1$, $\varepsilon _ {i2} = 0$, $D _ {i1} = X _ {i1}^{2} - 1 + \eta _ {i}$ ($\eta _ {i} \sim \mathrm{N}(0, 1)$ independent of $X _ {i1}$), and $D _ {i2} = 0$; then Conditions 1–4 all hold ($𝔼[X _ {i1}(X _ {i1}^{2} - 1)] = 𝔼[X _ {i1}^{3}] = 0$ and $\varepsilon _ {is}$ is $X _ {i}$-measurable hence conditionally independent of $D _ {i t}$ given $X _ {i}$), yet $𝔼[\ddot{D} _ {i1}\ddot{\varepsilon} _ {i1}]/𝔼[\ddot{D} _ {i1}^{2}] = 2/3 \ne 0$ biases the population two-way within projection slope of $\ddot{Y} _ {it}$ on $(\ddot{D} _ {it}, \ddot{X} _ {it})$ to $\theta + 2/3 \ne \theta$. (3) *Complete proof*: Under the repaired hypotheses, fix any $i, j \in \lbrace1, \dots, N\rbrace$ and $t, s \in \lbrace1, \dots, T\rbrace$. For $j = i$, `hansen_2022_probabilitystatistics :: Theorem 4.13` (Law of Iterated Expectations) and $𝔼[\varepsilon _ {is} \mid X _ {i}] = 0$ yield $𝔼[X _ {it}\varepsilon _ {is}] = 𝔼[X _ {it}𝔼[\varepsilon _ {is} \mid X _ {i}]] = 0$, while Condition 4 gives $𝔼[D _ {it}\varepsilon _ {is} \mid X _ {i}] = 𝔼[D _ {it} \mid X _ {i}]𝔼[\varepsilon _ {is} \mid X _ {i}] = 0$ a.s. and hence $𝔼[D _ {it}\varepsilon _ {is}] = 0$; for $j \ne i$, cross-unit independence and $𝔼[\varepsilon _ {js}] = 𝔼[𝔼[\varepsilon _ {js} \mid X _ {j}]] = 0$ give $𝔼[Z _ {it}\varepsilon _ {js}] = 𝔼[Z _ {it}]𝔼[\varepsilon _ {js}] = 0$. Since $\ddot{Z} _ {it}$ and $\ddot{\varepsilon} _ {it}$ are linear combinations of $\lbrace Z _ {jr}\rbrace _ {j,r}$ and $\lbrace\varepsilon _ {ks}\rbrace _ {k,s}$, bilinearity gives $𝔼[\ddot{Z} _ {it}\ddot{\varepsilon} _ {it}] = 0$ for all $(i, t)$. Applying (17.65) to Condition 1 eliminates $u _ {i} + v _ {t}$ to give $\ddot{Y} _ {it} = \ddot{Z} _ {it}^{\prime}(\theta, \beta^{\prime})^{\prime} + \ddot{\varepsilon} _ {it}$ while permitting arbitrary correlation of $(D _ {i}, X _ {i})$ with $(u _ {i}, v _ {t})$, so $(\theta, \beta^{\prime})^{\prime} = 𝑸 _ {\mathrm{TW}}^{-1}\bigl((NT)^{-1}\sum _ {i,t}𝔼[\ddot{Z} _ {it}\ddot{Y} _ {it}]\bigr)$ is uniquely identified. Finally, $Y _ {it}(1) - Y _ {it}(0) = \theta$ identically under Condition 1 and $X _ {i t}(1) = X _ {i t}(0)$, so $𝔼[Y _ {it}(1) - Y _ {it}(0) \mid X _ {it}] = 𝔼[Y _ {it}(1) - Y _ {it}(0) \mid X _ {i}] = \theta$ directly without invoking the invalid step $\ddot{D} _ {it} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \ddot{\varepsilon} _ {is} \mid \ddot{X} _ {it}$.

**Note.** The proof is given in the narrative passage opening 'To show Theorem 18.1' immediately after the four condition-commentary paragraphs following the statement box. The four paragraphs immediately following the statement box interpret Conditions 1-4 (additive separability, nonsingular two-way within design requiring variation across both time and individuals, regressor exogeneity, and conditional independence of treatment ruling out coincident shocks and anticipation or feedback effects). Section 18.3 Identification. Source passage: Ch_18/Ch_18.md, lines 102-109; proof lines 119-125; manuscript p. 657.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch18/DifferenceInDifferences.lean#L305-L369)
