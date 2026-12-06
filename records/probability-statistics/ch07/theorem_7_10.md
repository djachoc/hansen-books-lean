[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.10

**Depends on:** Theorem 7.1, Theorem 6.3

**Regime.** Random sample, common finite variance bound across the class, positive threshold.

**Delivers.** Uniform convergence in probability of the sample mean over the bounded-variance class.

**Statement.**
**Theorem 7.10** Let $ℱ _ {2}$ denote the set of distributions which satisfy $\mathop{\mathrm{var}}\nolimits[X] \leq B$ for some $B\lt\infty$. Then for all ${\epsilon\gt0}$, as $n \rightarrow \infty$

$$
    \sup _ {F \in \Im _ {2}} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \rightarrow 0.
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.**
The restriction $\mathop{\mathrm{var}}\nolimits[X] \leq B$ means that for all $F \in \Im _ {2}$,

$$
    \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\frac{1}{n} \mathop{\mathrm{var}}\nolimits[X] \leq \frac{1}{n} B . \qquad (7.3)
$$

By an application of Chebyshev's inequality (7.1) and then (7.3)

$$
    ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \leq \frac{\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]}{\epsilon^{2}} \leq \frac{B}{\epsilon^{2} n} .
$$

The right-hand-side does not depend on the distribution, only on the bound $B$. Thus

$$
    \sup _ {F \in \Im _ {2}} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \leq \frac{B}{\epsilon^{2} n} \rightarrow 0
$$

as $n \rightarrow \infty$.

**Note (printed slip).** The statement introduces the bounded-variance class as a script F with subscript 2; the supremum and the proof print it as ℑ with subscript 2. Both denote the same class.

**Note (printed slip).** The proof cites “Chebyshev's inequality (7.1)”. Chebyshev's inequality is Theorem 7.1; equation (7.1) is the definition of convergence in probability.

**Note (addendum).** Mathematical completion: The bound $B \in [0, \infty)$ must be fixed prior to forming the class $ℱ _ {2} = ℱ _ {2}(B) = \lbrace F \text{ on } ℝ : 𝔼 _ {F}[X^{2}] \lt \infty \text{ and } \mathop{\mathrm{var}}\nolimits _ {F}[X] \le B\rbrace$ (if 'for some $B \lt \infty$' were existential inside the set comprehension, $\bigcup _ {B \lt \infty} ℱ _ {2}(B)$ would equal the class of all finite-variance laws, over which the supremum is still ${1}$ since $F _ {p,\epsilon}$ in `Theorem 7.9` has finite variance). For fixed $B \ge 0$, $ℱ _ {2}(B)$ is non-empty (containing point masses), and for each $F \in ℱ _ {2}(B)$ with $(X _ {1}, \dots, X _ {n}) \stackrel{\text{i.i.d.}}{\sim} F$ and ${\epsilon \gt 0}$, $\lbrace\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon\rbrace \subseteq \lbrace\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \ge \epsilon\rbrace$ together with `Theorem 6.3` and `Theorem 7.1` yields $0 \le \sup _ {F \in ℱ _ {2}(B)} ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon] \le B / (\epsilon^{2} n) \to 0$ as $n \to \infty$. More generally, for any fixed $r \in (1, 2]$ and $B \ge 0$, uniform WLLN holds over $\lbrace F : 𝔼 _ {F}\vert X - 𝔼 _ {F}[X]\vert^{r} \le B\rbrace$ because the von Bahr–Esseen inequality (`hansen_2022_econometrics :: Result (Bahr-Esseen Inequality B.42)`; Davidson (1994, Theorem 15.17)) and `Theorem 7.3` give $ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon] \le \epsilon^{-r}𝔼 _ {F}\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert^{r} \le 2 B \epsilon^{-r} n^{1 - r} \to 0$.

**Note.** Section 7.12 Uniformity Over Distributions. Source passage: Ch_07/Ch_07.md, lines 377-381; proof lines 383-401; manuscript p. 158.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L228-L241). Also: [`theorem_7_10_finiteVarianceClass_iSup_eq_one`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L443-L455), [`theorem_7_10_bound`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L196-L206), [`theorem_7_10_tendsto`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L208-L226)
