[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition 14.6

**Depends on:** Definition 14.2

**Statement.**
**Definition 14.6** The **uniform coverage probability** of an interval estimator $C$ is $\inf\limits _ {F \in ℱ} ℙ[\theta \in C]$.

**Note (addendum).** Mathematical completion: Well-posedness requires a nonempty class of distributions $ℱ \ne \varnothing$ (over $\varnothing$, the infimum in the complete lattice $[0, 1]$ would vacuously equal ${1}$) and a deterministic parameter functional $\theta : ℱ \to ℝ$ well-defined on every $F \in ℱ$ (for example, $\theta(F) = 𝔼 _ {F}[X]$ when $𝔼 _ {F}\vert X\vert \lt \infty$ for all $F \in ℱ$), together with measurability of $\lbrace\theta(F) \in C\rbrace$ under $ℙ _ {F}$ for every $F \in ℱ$. Both the probability measure and the target value inside the infimum vary with $F$, so the uniform coverage probability is $\inf _ {F \in ℱ} ℙ _ {F}[\theta(F) \in C] \in [0, 1]$ (`hansen_2022_econometrics :: Definition (7.13 confidence interval)`, reducing to $\inf _ {\vartheta \in \Theta} ℙ _ {\vartheta}[\vartheta \in C]$ in a nuisance-free parametric family $ℱ = \lbrace P _ {\vartheta} : \vartheta \in \Theta\rbrace$).

**Note.** The class $ℱ$ is introduced in the sentence before the definition (“Let $ℱ$ be a class of distributions”). The infimum is taken over that class. Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 311-311; manuscript p. 302.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
