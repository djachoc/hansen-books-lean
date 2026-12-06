[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.11

**Depends on:** Theorem 8.9, Theorem 8.10, Theorem 5.15

**Regime.** Scalar plug-in target (k = 1), inherited: Theorem 8.9.

**Delivers.** Convergence in distribution of the studentized statistic to N(0,1).

**Statement.**
**Theorem 8.11** Under the assumptions of Theorem 8.9, $T \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1)$ as $n \rightarrow \infty$.

**Proof.**
When $k=1$ we can combine Theorems 8.9 and 8.10 to obtain the asymptotic distribution of the studentized statistic

$$
    T=\frac{\sqrt{n}(\widehat{\beta}-\beta)}{\sqrt{\widehat{V} _ {\beta}}} \underset{d}{\longrightarrow} \frac{\mathrm{\nobreakspace N}\left(0, V _ {\beta}\right)}{\sqrt{V _ {\beta}}} \sim \mathrm{N}(0,1) . \qquad (8.7)
$$

The final equality is by the property that affine functions of normal random variables are normally distributed (Theorem 5.15).

**Note (addendum).** Mathematical completion (missing non-degeneracy hypothesis $V _ \beta \gt 0$, zero-gradient counterexample, and complete derivation): Beyond the assumptions of `Theorem 8.9`, `Theorem 8.11` requires $k = 1$, $n \ge 2$, and the indispensable non-degeneracy condition $V _ \beta = 𝑯(\theta)^{\prime}𝑽𝑯(\theta) \gt 0$, i.e., $\nabla h(\theta) \notin \ker(𝑽)$ (in particular $\nabla h(\theta) \ne 0$; cf. `hansen_2022_econometrics :: Assumption 7.4`, `hansen_2022_econometrics :: Theorem 7.11`, `hansen_2022_econometrics :: Theorem 9.1`, and van der Vaart (1998, Example 2.9)). Without $V _ \beta \gt 0$, the literal statement is false even when $\widehat{V} _ \beta \gt 0$ almost surely for every $n \ge 2$: for $X _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $g(x) = x$, and $h(u) = u^2$ ($\theta = \beta = 0$, $V = 1$, $h^{\prime}(0) = 0$, so $V _ \beta = 0$), all hypotheses of `Theorem 8.9` hold and $\widehat{V} _ \beta = 4\bar{X} _ n^2 S _ n^2 \gt 0$ a.s. ($S _ n^2 = \frac{1}{n-1}\sum _ {i=1}^n (X _ i - \bar{X} _ n)^2 \xrightarrow{p} 1$), yet $T = \frac{\sqrt{n}\bar{X} _ n^2}{2\vert\bar{X} _ n\vert S _ n} = \frac{\vert\sqrt{n}\bar{X} _ n\vert}{2S _ n} \xrightarrow{d} \frac{1}{2}\vert\mathrm{N}(0, 1)\vert \not\sim \mathrm{N}(0, 1)$ (cf. Fang and Santos (2019, Theorem 2.1) and `hansen_2022_econometrics :: Example (9.17 powers of the mean)`; and if $X _ i \equiv 1$ a.s. with $g(x) = h(x) = x$, $\widehat{V} _ \beta = 0$ identically so $T = 0/0$). Under $k = 1$, $n \ge 2$, and $V _ \beta \gt 0$: `Theorem 8.9` gives $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \xi _ \beta \sim \mathrm{N}(0, V _ \beta)$; `Theorem 8.10` and `Theorem 7.7` (applied to $u \mapsto \sqrt{u}$ on $[0, \infty){}$) give $\sqrt{\widehat{V} _ \beta} \xrightarrow{p} \sqrt{V _ \beta} \gt 0$, so $ℙ(\widehat{V} _ \beta \gt 0) \to 1$ (setting $T := 0$ on the vanishing event $\lbrace\widehat{V} _ \beta = 0\rbrace$, as in `Mathlib` division); part 3 of `Theorem 8.7` (van der Vaart (1998, Lemma 2.8) and Davidson (1994, Theorem 22.14)) yields $T \xrightarrow{d} \xi _ \beta / \sqrt{V _ \beta}$; and `Theorem 5.15` gives $\xi _ \beta / \sqrt{V _ \beta} \sim \mathrm{N}(0, 1)$.

**Note.** The preceding derivation defines the statistic T in (8.7), combines the two plug-in results, and identifies the standardized normal limit. Section 8.13 t-ratios. Source passage: Ch_08/Ch_08.md, lines 308-308; proof lines 300-306; manuscript p. 173.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L572-L682)
