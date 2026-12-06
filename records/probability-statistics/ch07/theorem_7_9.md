[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.9

**Depends on:** Definition 6.7

**Regime.** Random sample of fixed size, class of distributions with a finite first absolute moment, positive threshold.

**Delivers.** Supremum of the deviation probability equals one at every fixed sample size.

**Statement.**
**Theorem 7.9** Let $ℱ$ denote the set of distributions for which $𝔼\vert X\vert\lt\infty$. Then for any sample size $n$ and any ${\epsilon\gt0}$

$$
    \sup _ {F \in \Im} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right]=1 . \qquad (7.2)
$$

**Proof.**
For any $p \in(0,1)$ define the two-point distribution

$$
    X=\left\lbrace\begin{array}{ccc}
    1 & \text { with probability } & 1-p \cr
    \frac{p-1}{p} & \text { with probability } & p .
    \end{array}\right.
$$

This random variable satisfies $𝔼\vert X\vert=2(1-p)\lt\infty$ so $F \in \Im$. It also satisfies $𝔼[X]=0$.

The probability that the entire sample consists of all 1's is $(1-p)^{n}$. When this occurs $\bar{X} _ {n}=1$. This means that for ${\epsilon\lt1}$

$$
    ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\epsilon\right] \geq ℙ\left[\bar{X} _ {n}=1\right]=(1-p)^{n} .
$$

Thus

$$
    \sup _ {F \in \Im} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \geq \sup _ {0\lt p\lt1} ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\epsilon\right] \geq \sup _ {0\lt p\lt1}(1-p)^{n}=1 .
$$

The first inequality is the statement that $\Im$ is larger than the class of two-point distriubtions. This demonstrates (7.2).

**Note (printed slip).** The statement introduces the class of distributions as a script F; the supremum and the proof print it as ℑ. Both denote the same class.

**Note (addendum).** Mathematical completion (valid proof of Theorem 7.9 for all ${\epsilon \gt 0}$): Under each $F \in ℱ = \lbrace F \text{ on } ℝ : 𝔼 _ {F}\vert X\vert \lt \infty\rbrace$, let $(X _ {1}, \dots, X _ {n}) \stackrel{\text{i.i.d.}}{\sim} F$ ($n \ge 1$; cf. `hansen_2022_econometrics :: Definition 6.3`). The printed proof only establishes (7.2) for ${0 \lt \epsilon \lt 1}$, because for ${\epsilon \ge 1}$ the event $\lbrace\bar{X} _ {n} = 1\rbrace$ does not imply $\lbrace\vert\bar{X} _ {n}\vert \gt \epsilon\rbrace$ (indeed, for the unscaled family in the text, $ℙ[\vert\bar{X} _ {n}\vert \gt 2] \le 1 - (1 - p)^{n} \to 0$ as $p \downarrow 0$). To cover every ${\epsilon \gt 0}$ and $n \ge 1$, rescale the two-point family by ${2\epsilon}$: for each $p \in (0, 1)$, let $F _ {p, \epsilon}$ assign probability ${1} - p$ to ${2\epsilon}$ and probability $p$ to $-2\epsilon(1 - p) / p$. Then $𝔼 _ {F _ {p,\epsilon}}[X] = 0$ and $𝔼 _ {F _ {p,\epsilon}}\vert X\vert = 4\epsilon(1 - p) \lt \infty$, so $F _ {p,\epsilon} \in ℱ$; since $\lbrace\forall i \le n,\thinspace X _ {i} = 2\epsilon\rbrace \subseteq \lbrace\bar{X} _ {n} = 2\epsilon\rbrace \subseteq \lbrace\vert\bar{X} _ {n} - 𝔼 _ {F _ {p,\epsilon}}[X]\vert \gt \epsilon\rbrace$ (${2\epsilon \gt \epsilon \gt 0}$), $1 \ge \sup _ {F \in ℱ} ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon] \ge \sup _ {0 \lt p \lt 1} (1 - p)^{n} = \lim _ {p \downarrow 0} (1 - p)^{n} = 1$. In fact, the supremum ${1}$ is *attained* (substantiating the prose claim preceding the proof): choosing any fixed $p \in (0, \frac{1}{2n})$, if $k = 0$ draws equal $-2\epsilon(1 - p) / p$ then $\bar{X} _ {n} = 2\epsilon \gt \epsilon$, while if $1 \le k \le n$ draws equal $-2\epsilon(1 - p) / p$ then $n\bar{X} _ {n} \le 2(n - 1)\epsilon - 2\epsilon(1 - p) / p = 2\epsilon(n - p^{-1}) \lt -2n\epsilon$, so $\bar{X} _ {n} \lt -2\epsilon \lt -\epsilon$ and hence $ℙ _ {F _ {p,\epsilon}}[\vert\bar{X} _ {n} - 𝔼 _ {F _ {p,\epsilon}}[X]\vert \gt \epsilon] = 1$ identically.

**Note.** Section 7.12 Uniformity Over Distributions. Source passage: Ch_07/Ch_07.md, lines 338-342; proof lines 348-371; manuscript p. 158.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L20-L108). Also: [`theorem_7_9_finiteVariance`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L355-L441), [`theorem_7_9_iSup`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L110-L122)
