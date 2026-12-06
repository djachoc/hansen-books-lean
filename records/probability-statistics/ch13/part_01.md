[Probability and Statistics: records](../README.md) / [`ch13`](../ch13.md) / part 1 of 3

### Definition (13.1 sampling model and parameter space)

**Depends on:** none

**Statement.**
Our maintained assumption is that some random vector $X$ has a distribution $F(x)$. Interest focuses on a real-valued (scalar) parameter of interest $\theta$ determined by $F \in ℱ$. The parameter space for $\theta$ is $\Theta$. Hypothesis tests will be constructed from a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ from the distribution $F$.

**Note (addendum).** Mathematical completion: Formally, let $X : \Omega \to ℝ^{d}$ ($d \ge 1$) have Borel probability law $P _ {F}$ with distribution function $F \in ℱ$, let $\theta : ℱ \to \Theta \subseteq ℝ$ be a well-defined statistical functional with image $\Theta = \lbrace\theta(F) : F \in ℱ\rbrace$, and let $(X _ {1}, \dots, X _ {n})$ ($n \ge 1$) be an i.i.d. sample governed by the $n$-fold product probability measure $P _ {F}^{\otimes n}$ on $((ℝ^{d})^{n}, ℬ((ℝ^{d})^{n}))$ (iterating Bass (2024, Definition (product measure))). Although this opening convention restricts $\theta$ to be scalar, Section 13.13 (`Theorem 13.6`) and Section 13.16 (`Definition (13.16 likelihood ratio test for a composite null)`) extend $\theta$ to a finite-dimensional vector parameter in $\Theta \subseteq ℝ^{m}$ ($m \ge 1$; compare `hansen_2022_econometrics :: Definition 9.1` and `hansen_2022_econometrics :: Definition 9.2`).

**Note.** Section 13.1 Introduction. Source passage: Ch_13/Ch_13.md, lines 9-9; manuscript p. 271.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (13.2 point hypothesis)

**Depends on:** Definition (13.1 sampling model and parameter space)

**Statement.**
A point hypothesis is the statement that $\theta$ equals a specific value $\theta _ {0}$ called the **hypothesized value**. This usage is a bit different from previous chapters where we used the notation $\theta _ {0}$ to denote the true parameter value. In contrast, the hypothesized value is that implied by a theory or hypothesis.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 13-13; manuscript p. 271.

---

### Definition 13.1

**Depends on:** Definition (13.2 point hypothesis)

**Statement.**
**Definition 13.1** The **null hypothesis**, written $ℍ _ {0}: \theta=\theta _ {0}$, is the restriction $\theta=\theta _ {0}$.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 21-21; manuscript p. 271.

---

### Definition 13.2

**Depends on:** Definition 13.1, Definition (13.1 sampling model and parameter space)

**Statement.**
**Definition 13.2** The **alternative hypothesis**, written $ℍ _ {1}: \theta \neq \theta _ {0}$, is the set $\left\lbrace\theta \in \Theta: \theta \neq \theta _ {0}\right\rbrace$.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 25-25; manuscript p. 271.

---

### Definition (13.2 one-sided and two-sided alternatives)

**Depends on:** Definition 13.1, Definition 13.2

**Statement.**
Alternative hypotheses can be **one-sided**: $ℍ _ {1}: \theta\gt\theta _ {0}$ or $ℍ _ {1}: \theta\lt\theta _ {0}$, or **two-sided**: $ℍ _ {1}: \theta \neq \theta _ {0}$. A one-sided alternative arises when the null lies on the boundary of the parameter space, e.g. $\Theta=\left\lbrace\theta \geq \theta _ {0}\right\rbrace$. This can be relevant in the context of a policy which is known to have a non-negative effect. A two-sided alternative arises when the hypothesized value lies in the interior of the parameter space. Two-sided alternatives are more common in applications than one-sided alternatives, but one-sided are simpler to analyze.

**Note (addendum).** Mathematical completion: Under `Definition 13.2` ($ℍ _ {1} = \Theta \setminus \Theta _ {0}$ with $\Theta _ {0} = \lbrace\theta _ {0}\rbrace \subseteq \Theta$), a one-sided alternative $ℍ _ {1} : \theta \gt \theta _ {0}$ is the exact complement of the point null $\Theta _ {0} = \lbrace\theta _ {0}\rbrace$ when the maintained parameter space is restricted to $\Theta = [\theta _ {0}, \infty)$ (and similarly $\Theta = (-\infty, \theta _ {0}]$ for $ℍ _ {1} : \theta \lt \theta _ {0}$). When the ambient parameter space is unrestricted (e.g., $\Theta = ℝ$ in `Theorem 13.2`, `Theorem 13.3`, and `hansen_2022_econometrics :: Definition (9.4 one-sided t tests)`), testing $ℍ _ {0} : \theta = \theta _ {0}$ against $ℍ _ {1} : \theta \gt \theta _ {0}$ either treats $[\theta _ {0}, \infty)$ as the maintained parameter submodel or equivalently tests the composite one-sided null $\Theta _ {0} = (-\infty, \theta _ {0}]$ against $\Theta _ {1} = (\theta _ {0}, \infty)$, for which any test with nondecreasing power $\theta \mapsto \pi(\theta)$ attains its worst-case Type I error on the boundary $\theta = \theta _ {0}$ ($\sup _ {\theta \le \theta _ {0}} \pi(\theta) = \pi(\theta _ {0}){}$).

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 29-29; manuscript p. 271-272.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (13.2 null distribution)

**Depends on:** Definition (13.1 sampling model and parameter space), Definition 13.1

**Statement.**
A hypothesis is a restriction on the distribution $F$. Let $F _ {0}$ be the distribution of $X$ under $ℍ _ {0}$. The set of null distributions $F _ {0}$ can be a singleton (a single distribution function), a parametric family, or a nonparametric family. The set is a singleton when $F(x \mid \theta)$ is parametric with $\theta$ fully determined by $ℍ _ {0}$. In this case $F _ {0}$ is the single model $F\left(x \mid \theta _ {0}\right)$. The set $F _ {0}$ is a parametric family when there are remaining free parameters. For example, if the model is $\mathrm{N}\left(\theta, \sigma^{2}\right)$ and $ℍ _ {0}: \theta=0$ then $F _ {0}$ is the class of models $\mathrm{N}\left(0, \sigma^{2}\right)$. This is a class as it varies across variance parameters $\sigma^{2}$. The set $F _ {0}$ is nonparametric when $F$ is nonparametric. For example, suppose that $F$ is the class of random variables with a finite mean. This is a nonparametric family. Consider the hypothesis $ℍ _ {0}: 𝔼[X]=0$. In this case the set $F _ {0}$ is the class of mean-zero random variables .

**Note (addendum).** Mathematical completion: Distinguish type-theoretically between the **null class** $ℱ _ {0} = \lbrace F \in ℱ : ℍ _ {0} \text{ holds}\rbrace \subseteq ℱ$ (introduced with distinct script notation in Section 13.17, `Definition 13.10`) and an individual **null distribution** $F _ {0} \in ℱ _ {0}$: this passage uses $F _ {0}$ for both when $ℱ _ {0} = \lbrace F _ {0}\rbrace$ is a singleton (`Definition 13.3`) and when $ℱ _ {0}$ is a composite family (`Definition 13.4`). In the parametric normal example $ℱ _ {0} = \lbrace\mathrm{N}(0, \sigma^{2}) : \sigma^{2} \gt 0\rbrace$, nondegeneracy requires $\sigma^{2} \in (0, \infty)$, and in the nonparametric mean-zero example $ℱ _ {0} = \lbrace F \in ℱ : \int _ {ℝ} \vert x\vert\thinspace dF(x) \lt \infty \text{ and } \int _ {ℝ} x\thinspace dF(x) = 0\rbrace$, finite first absolute moment (`Definition (9.5 integrable random variable)`) is required for $𝔼[X]$ to be well-defined.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 43-43; manuscript p. 272-273.

---

### Definition 13.3

**Depends on:** Definition (13.1 sampling model and parameter space)

**Statement.**
**Definition 13.3** A hypothesis $ℍ$ is **simple** if the set $\lbrace F \in ℱ: ℍ$ is true $\rbrace$ is a single distribution.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 47-47; manuscript p. 273.

---

### Definition 13.4

**Depends on:** Definition (13.1 sampling model and parameter space)

**Statement.**
**Definition 13.4** A hypothesis $ℍ$ is **composite** if the set $\lbrace F \in ℱ: ℍ$ is true $\rbrace$ has multiple distributions.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 49-49; manuscript p. 273.

---

### Definition (13.3 acceptance and rejection regions)

**Depends on:** Definition 13.1, Definition 13.2

**Statement.**
A hypothesis test is a **decision** is based on data. The decision either **accepts** the null hypothesis or **rejects** the null hypothesis in favor of the alternative hypothesis. We can describe these two decisions as "Accept $ℍ _ {0}$" and "Reject $ℍ _ {0}$".

The decision is based on the data and so is a mapping from the sample space to the decision set. One way to view a hypothesis test is as a division of the sample space into two regions $S _ {0}$ and $S _ {1}$. If the observed sample falls into $S _ {0}$ we accept $ℍ _ {0}$, while if the sample falls into $S _ {1}$ we reject $ℍ _ {0}$. The set $S _ {0}$ is called the **acceptance region** and the set $S _ {1}$ the **rejection** or **critical region**.

**Note (addendum).** Mathematical completion: For rejection probabilities under $P _ {F}^{\otimes n}$ (`Definition 13.5`) to be well-defined, $(S _ {0}, S _ {1})$ must form a **measurable partition** of the $n$-observation sample space $𝒳^{n}$: $S _ {0} \cap S _ {1} = \emptyset$, $S _ {0} \cup S _ {1} = 𝒳^{n}$, and $S _ {1} \in ℬ(𝒳^{n})$ (hence $S _ {0} = 𝒳^{n} \setminus S _ {1} \in ℬ(𝒳^{n}){}$). Such a deterministic partition corresponds to a **non-randomized test function** $\psi = \mathbb{1} _ {S _ {1}} : 𝒳^{n} \to \lbrace0, 1\rbrace$; in general measure-theoretic testing theory (Lehmann and Romano (2005, Theorem 3.2.1); van der Vaart (1998, Section 15.1); compare `hansen_2022_econometrics :: Example (9.5 randomized test with trivial power)`), to attain exact size $\alpha$ when test statistics or likelihood ratios have atoms (`Theorem 13.1`, `Theorem 13.5`), one enlarges the class of decision rules to Borel-measurable **randomized test functions** $\psi : 𝒳^{n} \to [0, 1]$, where $\psi(x)$ is the conditional probability of rejecting $ℍ _ {0}$ given sample realization $X = x$.

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 55-57; manuscript p. 273.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (13.3 test statistic and critical value)

**Depends on:** Definition (13.3 acceptance and rejection regions)

**Statement.**
An alternative way to express a decision rule is to construct a real-valued function of the data called a **test statistic**

$$
    T=T\left(X _ {1}, \ldots, X _ {n}\right)
$$

together with a **critical region** $C$. The statistic and critical region are constructed so that $T \in C$ for all samples in $S _ {1}$ and $T \notin C$ for all samples in $S _ {0}$. For many tests the critical region can be simplified to a **critical value** $c$, where $T \leq c$ for all samples in $S _ {0}$ and $T\gt c$ for all samples in $S _ {1}$. This is typical for most one-sided tests and most two-sided tests of multiple hypotheses. Two-sided tests of a scalar hypothesis typically take the form $\vert T\vert\gt c$ so the critical region is $C=\lbrace x:\vert x\vert\gt c\rbrace$.

**Note (addendum).** Mathematical completion: Well-posedness requires the test statistic $T : 𝒳^{n} \to ℝ$ (or $T : 𝒳^{n} \to [-\infty, +\infty]$) to be Borel measurable and the critical region $C \in ℬ(ℝ)$ to be a Borel set so that $S _ {1} = T^{-1}(C)$ and $S _ {0} = T^{-1}(ℝ \setminus C)$ are measurable events; when $T$ involves random denominators (such as $s^{2}$ in `Definition (13.8 t statistic for a mean)`), $T$ must either be assigned a measurable fallback convention on the zero-denominator event or evaluated under laws for which that event has probability zero. For symmetric two-sided critical regions $C = \lbrace x \in ℝ : \vert x\vert \gt c\rbrace$ (`hansen_2022_econometrics :: Definition (9.2 absolute t-statistic)`), one restricts to $c \ge 0$ (for $c \lt 0$, $C = ℝ$ rejects identically).

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 69-75; manuscript p. 274.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Procedure (13.3 hypothesis test decision rule)

**Depends on:** Definition (13.3 test statistic and critical value), Definition (13.3 acceptance and rejection regions)

**Statement.**
The hypothesis test then can be written as the decision rule:

1. Accept $ℍ _ {0}$ if $T \notin C$.
2. Reject $ℍ _ {0}$ if $T \in C$.

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 77-80; manuscript p. 274.

---

### Definition (13.4 Type I and Type II errors)

**Depends on:** Definition (13.3 acceptance and rejection regions)

**Statement.**
A decision could be correct or incorrect. An incorrect decision is an error. There are two types of errors, which statisticians have given the bland names "Type I" and "Type II". A false rejection of the null hypothesis $ℍ _ {0}$ (rejecting $ℍ _ {0}$ when $ℍ _ {0}$ is true) is a **Type I error**. A false acceptance of $ℍ _ {0}$ (accepting $ℍ _ {0}$ when $ℍ _ {1}$ is true) is a **Type II error**. Given the two possible states of the world $\left(ℍ _ {0}\right.$ or $\left.ℍ _ {1}\right)$ and the two possible decisions (Accept $ℍ _ {0}$ or Reject $ℍ _ {0}$), there are four possible pairings of states and decisions as is depicted in Table 13.1.

Table 13.1: Hypothesis Testing Decisions

| &nbsp; | Accept $ℍ _ {0}$ | Reject $ℍ _ {0}$ |
| :--- | :--- | :--- |
| $ℍ _ {0}$ true | Correct Decision | Type I Error |
| $ℍ _ {1}$ true | Type II Error | Correct Decision |

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 93-100; manuscript p. 275.

---

### Definition 13.5

**Depends on:** Definition (13.3 test statistic and critical value), Definition (13.3 acceptance and rejection regions)

**Statement.**
**Definition 13.5** The **power function** of a hypothesis test is the probability of rejection

$$
    \pi(F)=ℙ\left[\mathop{\mathrm{Reject}}\nolimits ℍ _ {0} \mid F\right]=ℙ[T \in C \mid F] .
$$

**Note (addendum).** Mathematical completion: In frequentist notation, $ℙ[\text{Reject } ℍ _ {0} \mid F] = ℙ[T \in C \mid F]$ is not a conditional probability given a random event $F$, but evaluation under the $n$-fold product probability measure $P _ {F}^{\otimes n}$ indexed by $F \in ℱ$, i.e., $\pi(F) := P _ {F}^{\otimes n}(T^{-1}(C)) = 𝔼 _ {P _ {F}^{\otimes n}}[\psi(X _ {1}, \dots, X _ {n})] \in [0, 1]$ for a measurable test $\psi : 𝒳^{n} \to [0, 1]$. When $ℱ = \lbrace F _ {\theta} : \theta \in \Theta\rbrace$ is an identifiable parametric model (`Definition 10.2`), the power function is equivalently written on the parameter space as $\pi(\theta) := \pi(F _ {\theta})$.

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 122-125; manuscript p. 277.

---

### Definition 13.6

**Depends on:** Definition (13.4 Type I and Type II errors), Definition 13.5, Definition (13.2 null distribution)

**Statement.**
**Definition 13.6** The **size** of a hypothesis test is the probability of a Type I error

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right]=\pi\left(F _ {0}\right) . \qquad (13.1)
$$

**Note (addendum).** Mathematical completion: Writing size as $\pi(F _ {0})$ yields a single scalar when the null hypothesis is simple ($ℱ _ {0} = \lbrace F _ {0}\rbrace$, `Definition 13.3`) or when the test is **similar** on $ℱ _ {0}$ ($\pi(F _ {0})$ is constant across all $F _ {0} \in ℱ _ {0}$, as for the pivotal Student $t$-test in `Theorem 13.2`). When $ℍ _ {0}$ is composite ($ℱ _ {0}$ contains multiple distributions and $\pi(F _ {0})$ varies with nuisance features of $F _ {0}$), $\pi(F _ {0})$ is the Type I error probability at a specific $F _ {0} \in ℱ _ {0}$, whereas the overall **size** of the test is the supremum $\sup _ {F _ {0} \in ℱ _ {0}} \pi(F _ {0})$ (termed **uniform size** in `Definition 13.10`; compare `hansen_2022_econometrics :: Definition (9.3 Type I error and size)`).

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 129-133; manuscript p. 277.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 13.7

**Depends on:** Definition (13.4 Type I and Type II errors), Definition 13.5, Definition 13.2

**Statement.**
**Definition 13.7** The **power** of a hypothesis test is the complement of the probability of a Type II error

$$
    1-ℙ\left[\text { Accept } ℍ _ {0} \mid ℍ _ {1}\right]=ℙ\left[\text { Reject } ℍ _ {0} \mid F\right]=\pi(F)
$$

for $F$ in $ℍ _ {1}$.

**Note (addendum).** Mathematical completion: In the display $1 - ℙ[\text{Accept } ℍ _ {0} \mid ℍ _ {1}] = ℙ[\text{Reject } ℍ _ {0} \mid F] = \pi(F)$, when $ℍ _ {1}$ is composite (`Definition 13.4`) there is no single scalar probability $ℙ[\text{Accept } ℍ _ {0} \mid ℍ _ {1}]$; rather, for each individual alternative law $F \in ℱ _ {1} := \lbrace F \in ℱ : ℍ _ {1} \text{ holds}\rbrace$, because $(S _ {0}, S _ {1})$ partitions $𝒳^{n}$ (or $\psi + (1 - \psi) \equiv 1$ for a randomized test $\psi$), the Type II error probability at $F$ is $\beta(F) := 𝔼 _ {P _ {F}^{\otimes n}}[1 - \psi] = 1 - \pi(F)$, and the power $1 - \beta(F) = \pi(F)$ is the restriction of $\pi$ to $ℱ _ {1}$.

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 135-141; manuscript p. 277.

---

### Definition (13.4 null sampling distribution)

**Depends on:** Definition (13.2 null distribution), Definition (13.3 test statistic and critical value)

**Statement.**
To calculate the size of a test observe that $T$ is a random variable so has a sampling distribution $G(x \mid F)=ℙ[T \leq x]$. In general this depends on the population distribution $F$. The sampling distribution evaluated at the null distribution $G _ {0}(x)=G\left(x \mid F _ {0}\right)$ is called the **null sampling distribution** – it is the distribution of the statistic $T$ when the null hypothesis is true.

**Note (addendum).** Mathematical completion: For each $F \in ℱ$, $G(x \mid F) := P _ {F}^{\otimes n}(\lbrace T \le x\rbrace)$ is a nondecreasing, right-continuous cumulative distribution function on $ℝ$ with $\lim _ {x \to -\infty} G(x \mid F) = 0$ and $\lim _ {x \to +\infty} G(x \mid F) = 1$ (provided $T$ is finite $P _ {F}^{\otimes n}$-almost surely). A single null sampling distribution $G _ {0}(x) = G(x \mid F _ {0})$ is uniquely determined by $ℍ _ {0}$ if and only if either $ℍ _ {0}$ is simple ($ℱ _ {0} = \lbrace F _ {0}\rbrace$) or $T$ is **pivotal** on $ℱ _ {0}$ (meaning $G(\cdot \mid F _ {0})$ does not depend on $F _ {0} \in ℱ _ {0}$, as in `Theorem 13.2`; compare the large-sample counterpart in `hansen_2022_econometrics :: Definition (9.3 asymptotically pivotal statistic)`).

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 145-145; manuscript p. 277.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (13.5 one-sided power and size)

**Depends on:** Definition 13.5, Definition 13.6, Definition 13.7, Definition (13.4 null sampling distribution)

**Regime.** Upper-tail test with rejection rule T > c and sampling distribution G under F. No moment condition.

**Delivers.** One-sided power and size as upper-tail probabilities and their trade-off as the critical value varies.

**Statement.**
Let's focus on one-sided tests with rejection region $T\gt c$. In this case the power function has the simple expression

$$
    \pi(F)=1-G(c \mid F) \qquad (13.2)
$$

and the size of the test is the power function evaluated at the null distribution $F _ {0}$. This is

$$
    \pi\left(F _ {0}\right)=1-G _ {0}(c) .
$$

Thus the choice of $c$ induces a trade-off between the two error types. Decreasing the probability of one error necessarily increases the other.

**Proof.**
Since any distribution function is monotonically increasing, the expression (13.2) shows that the power function is monotonically decreasing in the critical value $c$. This means that the probability of Type I error is monotonically decreasing in $c$ and the probability of Type II error is monotonically increasing in $c$ (the latter since the probability of Type II error is one minus the power function).

**Note (addendum).** Mathematical completion: Because $\lbrace T \gt c\rbrace = \lbrace T \le c\rbrace^{c}$, the identities $\pi(F) = 1 - G(c \mid F)$ and $\pi(F _ {0}) = 1 - G _ {0}(c)$ hold exactly for every (continuous, discrete, or mixed) CDF without continuity assumptions. However, a general CDF is **nondecreasing** (weakly increasing), not strictly increasing on intervals of zero probability mass: thus $c \mapsto \pi(F _ {0}) = 1 - G _ {0}(c)$ is nonincreasing and $c \mapsto 1 - \pi(F) = G(c \mid F)$ is nondecreasing, while the strict trade-off claim ("Decreasing the probability of one error necessarily increases the other") holds if and only if every interval carrying positive $G _ {0}$-mass also carries positive $G(\cdot \mid F)$-mass and vice versa (e.g., when $G _ {0}$ and $G(\cdot \mid F)$ are both strictly increasing on all of $ℝ$, as for normal or Student $t$ sampling distributions; strict increase on a common open interval alone is not enough, as the following counterexample shows with the common interval $(1, 2){}$). Counterexample without common support density: if $T \sim \mathrm{Uniform}(0, 2)$ under $F _ {0}$ and $T \sim \mathrm{Uniform}(1, 2)$ under $F _ {1}$, raising $c$ from ${0.5}$ to ${1}$ strictly decreases Type I error from ${0.75}$ to ${0.50}$ while Type II error $G(c \mid F _ {1}) = 0$ stays zero.

**Note.** Immediately after the displays the book uses monotonicity of the distribution function to compare the two error probabilities as c varies. Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 149-159, 162-162; proof lines 161-161; manuscript p. 277.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L73-L92)

---

### Definition (13.5 classical approach)

**Depends on:** Definition 13.6, Definition 13.7

**Statement.**
Since both error probabilities cannot be simultaneously reduced some sort of trade-off needs to be adopted. The **classical approach** initiated by Neyman and Pearson is to **control** the size of the test – meaning bounding the size so that the probability of a Type I error is known – and then picking the test so as to maximize the power subject to this constraint. This remains today the dominate approach in economics.

**Note (addendum).** Mathematical completion: Formally, the classical Neyman and Pearson (1933) paradigm restricts attention to the convex set of $\text{level-}\alpha$ measurable tests $\Psi _ {\alpha} := \lbrace\psi : 𝒳^{n} \to [0, 1] \text{ Borel measurable} : \sup _ {F _ {0} \in ℱ _ {0}} 𝔼 _ {P _ {F _ {0}}^{\otimes n}}[\psi] \le \alpha\rbrace$ and seeks $\psi^{\ast} \in \Psi _ {\alpha}$ maximizing $\pi _ {\psi}(F _ {1}) = 𝔼 _ {P _ {F _ {1}}^{\otimes n}}[\psi]$ for $F _ {1} \in ℱ _ {1}$ (compare `hansen_2022_econometrics :: Definition (9.3 Type I error and size)`). When $ℱ _ {0} = \lbrace F _ {0}\rbrace$ and $ℱ _ {1} = \lbrace F _ {1}\rbrace$ are simple, `Theorem 13.5` (Neyman-Pearson Lemma) guarantees an explicit maximizer $\psi^{\ast} \in \Psi _ {\alpha}$; when $ℱ _ {1}$ is composite, a single test maximizing power simultaneously at all $F _ {1} \in ℱ _ {1}$ (a uniformly most powerful test) exists in one-sided monotone likelihood ratio families (`Example (13.12 uniformly most powerful normal test)`) but generally fails to exist for two-sided or multidimensional alternatives.

**Note.** Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 164-164; manuscript p. 277.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Neyman, Jerzy and Egon S. Pearson (1933): “On the problem of the most efficient tests of statistical hypotheses,” *Philosophical Transactions of the Royal Society of London, Series A*, 231, 289-337. · [DOI 10.1098/rsta.1933.0009](https://doi.org/10.1098/rsta.1933.0009)

---

### Definition 13.8

**Depends on:** Definition 13.6

**Statement.**
**Definition 13.8** The **significance level** $\alpha \in(0,1)$ is the probability selected by the researcher to be the maximal acceptable size of the hypothesis test.

**Note (addendum).** Mathematical completion: Formally, a test $\psi$ has **level** (or **significance level**) $\alpha \in (0, 1)$ for $ℍ _ {0}$ if its size is bounded above by $\alpha$, i.e., $\sup _ {F _ {0} \in ℱ _ {0}} \pi(F _ {0}) \le \alpha$. Thus level $\alpha$ is the researcher-chosen upper bound on acceptable Type I error, whereas size $\sup _ {F _ {0} \in ℱ _ {0}} \pi(F _ {0})$ (`Definition 13.6`, `Definition 13.10`) is the actual worst-case Type I error probability of the test: every $\text{size-}\alpha$ test has level $\alpha$, and a $\text{level-}\alpha$ test with $\sup _ {F _ {0} \in ℱ _ {0}} \pi(F _ {0}) \lt \alpha$ (as inevitably occurs for non-randomized tests when $1 - \alpha \notin G _ {0}(ℝ){}$) is called **conservative**.

**Note.** Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 166-166; manuscript p. 277.

---

### Procedure (13.5 one-sided test)

**Depends on:** Definition (13.5 classical approach), Definition 13.8, Definition (13.4 null sampling distribution), Definition (13.3 test statistic and critical value), Result (13.5 one-sided power and size)

**Statement.**
Let's describe how the classical approach works for a one-sided test. You first select the significance level $\alpha$. Following convention we will illustrate with $\alpha=0.05$. Second, you select a test statistic $T$ and determine its null sampling distribution $G _ {0}$. For example, if $T$ is a sample mean from a normal population it has the null sampling distribution $G _ {0}(x)=\Phi(x / \sigma)$ for some $\sigma$. Third, you select the critical value $c$ so that the size of the test is smaller than the signficance level

$$
    1-G _ {0}(c) \leq \alpha . \qquad (13.3)
$$

Since $G _ {0}$ is monotonically increasing we can invert the function. The inverse $G _ {0}^{-1}$ of a distribution is its quantile function. We can write the solution to (13.3) as

$$
    c=G _ {0}^{-1}(1-\alpha) . \qquad (13.4)
$$

This is the $1-\alpha$ quantile of the null sampling distribution. For example, when $G _ {0}(x)=\Phi(x / \sigma)$ the critical value (13.4) equals $c=\sigma Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is is the $1-\alpha$ quantile of N(0,1), e.g. $Z _ {.95}=1.645$. Fourth, you calculate the statistic $T$ on the dataset. Finally, you accept $ℍ _ {0}$ if $T \leq c$ and reject $ℍ _ {0}$ if $T\gt c$. This approach yields a test with size equal to $\alpha$ as desired.

**Note (addendum).** Mathematical completion: For a general right-continuous nondecreasing null CDF $G _ {0}$, the quantile function in (13.4) must be defined as the **generalized inverse** $G _ {0}^{-1}(u) := \inf\lbrace x \in ℝ : G _ {0}(x) \ge u\rbrace$ for $u \in (0, 1)$ (`Definition (2.9 quantiles and percentiles)`; van der Vaart (1998, Lemma 21.1)). By right-continuity of $G _ {0}$, the exact Galois switching equivalence $G _ {0}(c) \ge 1 - \alpha \iff c \ge G _ {0}^{-1}(1 - \alpha)$ holds for all $c \in ℝ$ and $\alpha \in (0, 1)$ (van der Vaart (1998, Lemma 21.1)), so $c = G _ {0}^{-1}(1 - \alpha)$ is always the smallest critical value satisfying the $\text{level-}\alpha$ constraint $1 - G _ {0}(c) \le \alpha$ in (13.3); however, exact equality $1 - G _ {0}(c) = \alpha$ holds if and only if $1 - \alpha \in G _ {0}(ℝ)$ (`Theorem 13.1`). In the illustrating normal example $G _ {0}(x) = \Phi(x/\sigma)$, $\mu _ {0} = 0$ is assumed and ${\sigma \gt 0}$ denotes the null standard deviation of $T$ (e.g., $\sigma _ {X}/\sqrt{n}$ for an i.i.d. sample mean, with $Z _ {0.95} = \Phi^{-1}(0.95) \approx 1.64485$).

**Note.** Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 174-186; manuscript p. 278-279.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 13.1

**Depends on:** Procedure (13.5 one-sided test), Definition 13.6, Result (13.5 one-sided power and size)

**Regime.** Random sample, upper-tail rejection rule with critical value given by the null quantile, no moment condition.

**Delivers.** Exact size at the selected significance level.

**Statement.**
**Theorem 13.1** If $c=G _ {0}^{-1}(1-\alpha)$ the size of a hypothesis test equals the significance level $\alpha$.

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right]=\alpha .
$$

**Proof.**
Let's describe how the classical approach works for a one-sided test. You first select the significance level $\alpha$. Following convention we will illustrate with $\alpha=0.05$. Second, you select a test statistic $T$ and determine its null sampling distribution $G _ {0}$. For example, if $T$ is a sample mean from a normal population it has the null sampling distribution $G _ {0}(x)=\Phi(x / \sigma)$ for some $\sigma$. Third, you select the critical value $c$ so that the size of the test is smaller than the signficance level

$$
    1-G _ {0}(c) \leq \alpha . \qquad (13.3)
$$

Since $G _ {0}$ is monotonically increasing we can invert the function. The inverse $G _ {0}^{-1}$ of a distribution is its quantile function. We can write the solution to (13.3) as

$$
    c=G _ {0}^{-1}(1-\alpha) . \qquad (13.4)
$$

This is the $1-\alpha$ quantile of the null sampling distribution. For example, when $G _ {0}(x)=\Phi(x / \sigma)$ the critical value (13.4) equals $c=\sigma Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is is the $1-\alpha$ quantile of N(0,1), e.g. $Z _ {.95}=1.645$. Fourth, you calculate the statistic $T$ on the dataset. Finally, you accept $ℍ _ {0}$ if $T \leq c$ and reject $ℍ _ {0}$ if $T\gt c$. This approach yields a test with size equal to $\alpha$ as desired.

**Note (addendum).** Mathematical completion: For a fixed $\alpha \in (0, 1)$ and a unique null CDF $G _ {0}$ (simple $ℍ _ {0}$ or pivotal $T$), setting $c = G _ {0}^{-1}(1 - \alpha) := \inf\lbrace x \in ℝ : G _ {0}(x) \ge 1 - \alpha\rbrace$ guarantees level control $ℙ[T \gt c \mid F _ {0}] = 1 - G _ {0}(c) \le \alpha$ unconditionally, and yields **exact size $\alpha$ if and only if $1 - \alpha \in G _ {0}(ℝ)$**—hence for **all** $\alpha \in (0, 1)$ **if and only if $G _ {0}$ is continuous on $ℝ$** (van der Vaart (1998, Lemma 21.1)). *Proof*: Since $\lim _ {x \to -\infty} G _ {0}(x) = 0 \lt 1 - \alpha \lt 1 = \lim _ {x \to +\infty} G _ {0}(x)$, $c \in ℝ$ is finite and right-continuity gives $G _ {0}(c) \ge 1 - \alpha$, while $G _ {0}(x) \lt 1 - \alpha$ for all $x \lt c$ gives $G _ {0}(c-) = \lim _ {x \uparrow c} G _ {0}(x) \le 1 - \alpha$. If $G _ {0}$ is continuous at $c$, $G _ {0}(c-) = G _ {0}(c)$ forces $G _ {0}(c) = 1 - \alpha$ and $ℙ[T \gt c \mid F _ {0}] = \alpha$; conversely, if $G _ {0}$ has a jump at $x _ {0}$ with $G _ {0}(x _ {0}-) \lt G _ {0}(x _ {0})$, then for every $\alpha \in (1 - G _ {0}(x _ {0}), 1 - G _ {0}(x _ {0}-))$ we have $c = G _ {0}^{-1}(1 - \alpha) = x _ {0}$ and $ℙ[T \gt c \mid F _ {0}] = 1 - G _ {0}(x _ {0}) \lt \alpha$ (e.g., for $T \sim \mathrm{Bernoulli}(0.5)$ and $\alpha = 0.05$, $c = G _ {0}^{-1}(0.95) = 1$ gives $ℙ[T \gt 1 \mid F _ {0}] = 0 \lt 0.05$; achieving exact size $\alpha$ requires the boundary-randomized test $\psi(X) = \mathbb{1}\lbrace T \gt c\rbrace + \gamma\mathbb{1}\lbrace T = c\rbrace$ with $\gamma = (G _ {0}(c) - (1 - \alpha))/(G _ {0}(c) - G _ {0}(c-)) \in (0, 1){}$).

**Note.** The preceding five-step construction gives the argument by inverting the upper-tail size constraint. Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 188-192; proof lines 174-186; manuscript p. 279.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L109-L154). Also: [`theorem_13_1_randomized`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L156-L207)

---

### Result (13.6 two-sided critical value)

**Depends on:** Definition 13.5, Definition 13.6, Definition 13.8, Definition (13.4 null sampling distribution)

**Regime.** Random sample, two-sided rejection for an absolute statistic above a cutoff, null distribution symmetric about zero, no moment condition.

**Delivers.** The symmetric two-sided critical value as a null quantile.

**Statement.**
For a two-sided test the critical value $c$ is selected so that the size equals the significance level. Assuming $G _ {0}$ is symmetric about zero this is

$$
    2\left(1-G _ {0}(c)\right) \leq \alpha
$$

which has solution

$$
    c=G _ {0}^{-1}(1-\alpha / 2) .
$$

**Proof.**
Take the case of two-sided tests where the critical region is $\vert T\vert\gt c$. In this case the power function equals

$$
    \pi(F)=1-G(c \mid F)+G(-c \mid F) .
$$

The size is

$$
    \pi\left(F _ {0}\right)=1-G _ {0}(c)+G _ {0}(-c) .
$$

When the null sampling distribution is symmetric about zero (as in the case of the normal distribution) then the latter can be written as

$$
    \pi\left(F _ {0}\right)=2\left(1-G _ {0}(c)\right) .
$$

**Note (addendum).** Mathematical completion: Three regularity details are needed in the derivation and statement: (1) *Nonnegativity* $c \ge 0$: Only for $c \ge 0$ are $\lbrace T \gt c\rbrace$ and $\lbrace T \lt -c\rbrace$ disjoint; for $c \lt 0$, $\lbrace\vert T\vert \gt c\rbrace = ℝ$ has probability ${1}$ while $1 - G(c \mid F) + G(-c \mid F)$ can exceed ${1}$. Under symmetry about zero ($T \stackrel{d}{=} -T$ under $F _ {0}$), $ℙ[T \lt 0 \mid F _ {0}] = ℙ[T \gt 0 \mid F _ {0}] \le 1/2$, so for any $\alpha \in (0, 1)$ and every $x \lt 0$ we have $G _ {0}(x) \le ℙ[T \lt 0 \mid F _ {0}] \le 1/2 \lt 1 - \alpha/2$ and hence $c = G _ {0}^{-1}(1 - \alpha/2) := \inf\lbrace x \in ℝ : G _ {0}(x) \ge 1 - \alpha/2\rbrace \ge 0$ (van der Vaart (1998, Lemma 21.1)). (2) *Atom at* $-c$ *in the intermediate displays*: Because $ℙ[T \lt -c \mid F] = G((-c)- \mid F) = G(-c \mid F) - ℙ[T = -c \mid F]$, the first two displays $\pi(F) = 1 - G(c \mid F) + G(-c \mid F)$ and $\pi(F _ {0}) = 1 - G _ {0}(c) + G _ {0}(-c)$ require $ℙ[T = -c] = 0$ (e.g., if $T = 0$ a.s. under $F _ {0}$ and $c = 0$, $ℙ[\vert T\vert \gt 0] = 0$ whereas $1 - G _ {0}(0) + G _ {0}(0) = 1$). Nevertheless, for $c \ge 0$ and any $T$ symmetric about zero under $F _ {0}$, $ℙ[T \lt -c \mid F _ {0}] = ℙ[-T \lt -c \mid F _ {0}] = ℙ[T \gt c \mid F _ {0}] = 1 - G _ {0}(c)$ holds directly without continuity, so $\pi(F _ {0}) = 2(1 - G _ {0}(c))$ is always valid and $c = G _ {0}^{-1}(1 - \alpha/2)$ always yields level $\pi(F _ {0}) \le \alpha$. (3) *Exact size* $\alpha$: Achieving $\pi(F _ {0}) = \alpha$ requires $1 - \alpha/2 \in G _ {0}(ℝ)$, which holds for all $\alpha \in (0, 1)$ if and only if $G _ {0}$ is continuous on $[0, \infty)$.

**Note.** The preceding displays calculate the two tails of the power function and simplify the null probability using symmetry. Section 13.6 Two-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 245-255; proof lines 227-243; manuscript p. 281.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L217-L279). Also: [`result_13_6_two_sided_critical_value_iff`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L281-L302)

---

### Result (13.7 interpretation of nonrejection)

**Depends on:** Definition 13.6, Definition 13.7

**Regime.** Classical size-controlled tests, alternatives with power below one, no moment condition.

**Delivers.** Failure to reject is compatible with a false null hypothesis.

**Statement.**
Spoiler alert: The decision "Accept $ℍ _ {0}$" does not mean $ℍ _ {0}$ is true.

**Proof.**
The classical approach prioritizes the control of Type I error. This means we require strong evidence to reject $ℍ _ {0}$. The size of a test is set to be a small number, typically 0.05. Continuity of the power function means that power is small (close to 0.05) for alternatives close to the null hypothesis. Power can also be small for alternatives far from the null hypothesis when the amount of information in the data is small. Suppose the power of a test is 25\%. This means that in 3 of 4 samples the test does not reject even though the null hypothesis is false and the alternative hypothesis is true. If the power is 50\% the likelihood of accepting the null hypothesis is equal to a coin flip. Even if the power is 80\% the probability is 20\% that the null hypothesis is accepted. The bottom line is that failing to reject $ℍ _ {0}$ does not meant that $ℍ _ {0}$ is true.

**Note (addendum).** Mathematical completion: Formally, for any non-trivial $\text{size-}\alpha$ test ($\alpha \in (0, 1){}$), the acceptance region $S _ {0}$ satisfies $P _ {F _ {0}}^{\otimes n}(S _ {0}) = 1 - \alpha \gt 0$; hence for every alternative $F \in ℱ _ {1}$ with $P _ {F _ {0}}^{\otimes n} \ll P _ {F}^{\otimes n}$ (Bass (2024, Definition 13.1); e.g., any parametric model whose density support does not vary with $\theta$), $P _ {F}^{\otimes n}(S _ {0}) = 1 - \pi(F) \gt 0$, so nonrejection occurs with strictly positive probability under $F$ (and in a Bayesian model with positive prior mass on both $ℍ _ {0}$ and $ℍ _ {1}$, $ℙ[ℍ _ {1} \mid X \in S _ {0}] \gt 0$). Furthermore, whenever $\theta \mapsto P _ {\theta}^{\otimes n}$ is continuous at $\theta _ {0}$ in total variation distance (for instance via Scheffé's theorem when $\theta \mapsto f(x \mid \theta)$ is $\mu$-a.e. continuous at $\theta _ {0}$), $\vert\pi(\theta) - \alpha\vert = \vert 𝔼 _ {\theta}[\psi] - 𝔼 _ {\theta _ {0}}[\psi]\vert \le \Vert P _ {\theta}^{\otimes n} - P _ {\theta _ {0}}^{\otimes n}\Vert _ {\mathrm{TV}} = \frac{1}{2}\int \vert f _ {n}(x \mid \theta) - f _ {n}(x \mid \theta _ {0})\vert\thinspace d\mu^{\otimes n}(x) \to 0$ as $\theta \to \theta _ {0}$, proving $\lim _ {\theta \to \theta _ {0}}(1 - \pi(\theta)) = 1 - \alpha \gt 0$.

**Note.** The next paragraph relates acceptance under an alternative to the power and illustrates the argument at three power levels. The following paragraph recommends the wording “Fail to Reject” for this decision. Section 13.7 What Does "Accept $ℍ _ {0}$" Mean About $ℍ _ {0}$? Source passage: Ch_13/Ch_13.md, lines 273-273; proof lines 275-275; manuscript p. 282.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L304-L318)

---

### Definition (13.8 t statistic for a mean)

**Depends on:** Definition (13.3 test statistic and critical value), Definition (13.2 one-sided and two-sided alternatives)

**Statement.**
We start by considering tests for the mean. Let $\mu=𝔼[X]$ and consider the hypothesis $ℍ _ {0}: \mu=\mu _ {0}$. The t-statistic for $ℍ _ {0}$ is

$$
    T=\frac{\bar{X} _ {n}-\mu _ {0}}{\sqrt{s^{2} / n}}
$$

where $\bar{X} _ {n}$ is the sample mean and $s^{2}$ is the sample variance. The decision depends on the alternative. For the one-sided alternative $ℍ _ {1}: \mu\gt\mu _ {0}$ the test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $T\gt c$ for some $c$. For the one-sided alternative $ℍ _ {1}: \mu\lt\mu _ {0}$ the test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $T\lt c$. For the two-sided alternative $ℍ _ {1}: \mu \neq \mu _ {0}$ the test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt c$, or equivalently if $T^{2}\gt c^{2}$.

If the variance $\sigma^{2}$ is known it can be substituted in the formula for $T$. In this case some textbooks call $T$ a $z$-statistic.

**Note (addendum).** Mathematical completion: Defining the unbiased sample variance $s^{2} = \frac{1}{n-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ requires sample size $n \ge 2$, and forming $T = (\bar{X} _ {n} - \mu _ {0})/\sqrt{s^{2}/n}$ requires $s^{2} \gt 0$ (which holds with probability ${1}$ when $X _ {i}$ has a continuous distribution, whereas discrete laws have $ℙ[s^{2} = 0] \gt 0$ and require an explicit measurable convention on $\lbrace s^{2} = 0\rbrace$; similarly, the known-variance $z$-statistic requires ${\sigma \gt 0}$, and the affine rewrite $\bar{X} _ {n} \gt \mu _ {0} + c\sqrt{s^{2}/n}$ agrees with $T \gt c$ on $\lbrace s^{2} \gt 0\rbrace$). Finally, the equivalence $\lbrace\vert T\vert \gt c\rbrace = \lbrace T^{2} \gt c^{2}\rbrace$ requires $c \ge 0$.

**Note.** Section 13.8 t Test with Normal Sampling. Source passage: Ch_13/Ch_13.md, lines 285-293; manuscript p. 283.

---

### Theorem 13.2

**Depends on:** Definition (13.8 t statistic for a mean), Theorem 13.1, Result (13.6 two-sided critical value), Definition 13.8

**Regime.** i.i.d. normal observations with unknown variance, Student t statistic based on the sample variance.

**Delivers.** Exact size for the upper-tail, lower-tail and two-sided Student t tests for a mean.

**Statement.**
**Theorem 13.2** In the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$:

1. The t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\gt\mu _ {0}$ rejects if $T\gt q _ {1-\alpha}$ where $q _ {1-\alpha}$ is the $1-\alpha$ quantile of the $t _ {n-1}$ distribution.
2. The t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\lt\mu _ {0}$ rejects if $T\lt q _ {\alpha}$.
3. The t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$ rejects if $\vert T\vert\gt q _ {1-\alpha / 2}$.

These tests have exact size $\alpha$.

**Proof.**
It is desirable to select the critical value to control the size. This requires that we know the null sampling distribution $G _ {0}(x)$ of the statistic $T$. This is possible for the normal sampling model. That is, when $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ the exact distribution $G _ {0}(x)$ of $T$ is student t with $n-1$ degress of freedom.

Let's consider the test against $ℍ _ {1}: \mu\gt\mu _ {0}$. As described in the previous sections, for a given significance level $\alpha$ the goal is to find $c$ so that

$$
    1-G _ {0}(c) \leq \alpha
$$

which has the solution

$$
    c=G _ {0}^{-1}(1-\alpha)=q _ {1-\alpha},
$$

the $1-\alpha$ quantile of the student t distribution with $n-1$ degrees of freedom. Similarly, the test against $ℍ _ {1}: \mu\lt\mu _ {0}$ rejects if $T\lt q _ {\alpha}$.

Now consider a two-sided test. As previously described, the goal is to find $c$ so that

$$
    2\left(1-G _ {0}(c)\right) \leq \alpha
$$

which has the solution

$$
    c=G _ {0}^{-1}(1-\alpha / 2)=q _ {1-\alpha / 2} .
$$

The test rejects if $\vert T\vert\gt q _ {1-\alpha / 2}$. Equivalently, the test rejects if $T^{2}\gt q _ {1-\alpha / 2}^{2}$.

**Note (addendum).** Mathematical completion: Assume $(X _ {1}, \dots, X _ {n})$ are i.i.d. $\mathrm{N}(\mu, \sigma^{2})$ with $n \ge 2$, unknown $\sigma^{2} \in (0, \infty)$ (if $\sigma^{2} = 0$, $s^{2} = 0$ a.s. and $T = 0/0$ is undefined), and $\alpha \in (0, 1)$. Under any null distribution $\mathrm{N}(\mu _ {0}, \sigma^{2})$ ($\sigma^{2} \gt 0$), $s^{2} \gt 0$ a.s. and `Theorem 6.13` gives $T = \sqrt{n}(\bar{X} _ {n} - \mu _ {0})/s \sim t _ {n-1}$ (compare the normal linear regression generalization in `hansen_2022_econometrics :: Theorem 5.8`), whose law is independent of the nuisance parameter $\sigma^{2} \gt 0$; thus $T$ is **pivotal** and all three tests are **similar** with exact uniform size $\sup _ {\sigma^{2} \gt 0} ℙ _ {\mu _ {0}, \sigma^{2}}[\text{Reject}] = \alpha$ (`Definition 13.10`). Because the $t _ {n-1}$ density is continuous, strictly positive, and even on $ℝ$, its CDF $G _ {n-1}$ is continuous and strictly increasing with $G _ {n-1}(-x) = 1 - G _ {n-1}(x)$ and $q _ {\alpha} = -q _ {1-\alpha}$: (1) $ℙ _ {\mu _ {0}, \sigma^{2}}[T \gt q _ {1-\alpha}] = 1 - G _ {n-1}(q _ {1-\alpha}) = \alpha$ by `Theorem 13.1`; (2) continuity at $q _ {\alpha}$ gives $ℙ _ {\mu _ {0}, \sigma^{2}}[T \lt q _ {\alpha}] = G _ {n-1}(q _ {\alpha}-) = G _ {n-1}(q _ {\alpha}) = \alpha$; and (3) since $\alpha \in (0, 1)$ implies $q _ {1-\alpha/2} \gt 0$, `Result (13.6 two-sided critical value)` gives $ℙ _ {\mu _ {0}, \sigma^{2}}[\vert T\vert \gt q _ {1-\alpha/2}] = 2(1 - G _ {n-1}(q _ {1-\alpha/2})) = \alpha$. Under general $\mu \in ℝ$, $T \sim t _ {n-1}(\delta)$ (noncentral $t$ with $\delta = \sqrt{n}(\mu - \mu _ {0})/\sigma$), and in this two-parameter exponential family all three Student $t$-tests are **uniformly most powerful unbiased (UMPU)** (and UMP scale-invariant) of level $\alpha$ (Lehmann and Romano (2005, Theorem 5.1.1); van der Vaart (1998, Example 15.8)).

**Note.** The preceding discussion gives the Student null law and inverts its one-sided and two-sided tail probabilities. Section 13.8 t Test with Normal Sampling. Source passage: Ch_13/Ch_13.md, lines 327-333; proof lines 297-325; manuscript p. 283.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L320-L373). Also: [`theorem_13_2_similar`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L375-L409)

---

### Definition 13.9

**Depends on:** Definition 13.6

**Statement.**
**Definition 13.9** The **asymptotic size** of a test is the limiting probability of a Type I error as $n \rightarrow \infty$

$$
    \alpha=\limsup _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right] .
$$

**Note (addendum).** Mathematical completion: Because $a _ {n}(F _ {0}) := ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] \in [0, 1]$ is a bounded real sequence for any sequence of measurable tests $\lbrace\psi _ {n}\rbrace _ {n \ge 1}$, $\limsup _ {n \to \infty} a _ {n}(F _ {0})$ always exists in $[0, 1]$ even when $\lim _ {n \to \infty} a _ {n}(F _ {0})$ fails to exist (compare `hansen_2022_econometrics :: Definition (9.3 asymptotic size)`). Note the symbol overload in this display: `Definition 13.8` uses $\alpha$ for the target significance level, whereas here $\alpha$ denotes the test's limiting Type I error at a fixed $F _ {0}$ (for a composite null $ℱ _ {0}$, pointwise asymptotic size over $ℱ _ {0}$ is $\sup _ {F _ {0} \in ℱ _ {0}} \limsup _ {n \to \infty} a _ {n}(F _ {0})$, which is strictly weaker in general than the uniform asymptotic size $\limsup _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} a _ {n}(F _ {0})$ in `Definition (13.17 uniform asymptotic size)`).

**Note.** Section 13.9 Asymptotic t-test. Source passage: Ch_13/Ch_13.md, lines 361-365; manuscript p. 284.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 13.3

**Depends on:** Definition (13.8 t statistic for a mean), Definition 13.9

**Regime.** i.i.d. sample with finite mean and variance.

**Delivers.** Asymptotic size at the selected level for upper-tail, lower-tail and two-sided tests of a mean.

**Statement.**
**Theorem 13.3** If $X$ has finite mean $\mu$ and variance $\sigma^{2}$, then

1. The asymptotic t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\gt\mu _ {0}$ rejects if $T\gt Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is the $1-\alpha$ quantile of the standard normal distribution.
2. The asymptotic t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\lt\mu _ {0}$ rejects if $T\lt Z _ {\alpha}$.
3. The asymptotic t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$ rejects if $\vert T\vert\gt Z _ {1-\alpha / 2}$.

These tests have asymptotic size $\alpha$.

**Proof.**
Again consider tests for the mean. The t-statistic for $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\gt\mu _ {0}$ is

$$
    T=\frac{\bar{X} _ {n}-\mu _ {0}}{\sqrt{s^{2} / n}} .
$$

The statistic can also be constructed with $\widehat{\sigma}^{2}$ instead of $s^{2}$. The test rejects $ℍ _ {0}$ if $T\gt c$. This has size

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right]=ℙ\left[T\gt c \mid F _ {0}\right]
$$

which is generally unknown. However, since $T$ is asymptotically standard normal, as $n \rightarrow \infty$

$$
    ℙ\left[T\gt c \mid F _ {0}\right] \rightarrow ℙ[\mathrm{N}(0,1)\gt c]=1-\Phi(c) .
$$

This suggests using the critical value $c=Z _ {1-\alpha}$ from the normal distribution. For $n$ reasonably large (e.g. $n \geq 60$) this is essentially the same as using student-t quantiles.

The test "Reject $ℍ _ {0}$ if $T\gt Z _ {1-\alpha}$" does not control the exact size of the test. Instead it controls the asymptotic (large sample) size of the test.

**Note (addendum).** Mathematical completion: Assume $(X _ {1}, \dots, X _ {n})$ are i.i.d. with finite mean $\mu$, **strictly positive** finite variance $0 \lt \sigma^{2} = \mathop{\mathrm{var}}\nolimits[X] \lt \infty$, $n \ge 2$ (with any measurable finite convention on $\lbrace s^{2} = 0\rbrace$), and $\alpha \in (0, 1)$ (compare `hansen_2022_econometrics :: Theorem 9.1` and `hansen_2022_econometrics :: Definition (9.4 one-sided t tests)`). Positivity $\sigma^{2} \gt 0$ is essential: if $X = \mu _ {0}$ a.s. ($\sigma^{2} = 0$), then $\bar{X} _ {n} = \mu _ {0}$ and $s^{2} = 0$ for all $n$, leaving $T = 0/0$ undefined (and setting $T := 0$ yields rejection probability ${0 \ne \alpha}$ for $\alpha \lt 1/2$). *Complete proof for parts 1--3*: Under $\mu = \mu _ {0}$ with $0 \lt \sigma^{2} \lt \infty$, `Theorem 8.3` gives $\sqrt{n}(\bar{X} _ {n} - \mu _ {0})/\sigma \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$, while `Theorem 7.4` applied to $X _ {i}$ and $X _ {i}^{2}$ plus `Theorem 7.7` give $\widehat{\sigma}^{2} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - \bar{X} _ {n}^{2} \xrightarrow{p} \sigma^{2} \gt 0$ and $s^{2} = \frac{n}{n-1}\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2} \gt 0$ (so $ℙ[s^{2} \gt 0] \to 1$ and $\sqrt{s^{2}/\sigma^{2}} \xrightarrow{p} 1$). By `Theorem 8.7` (Slutsky), $T \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ (whether formed with $s^{2}$ or $\widehat{\sigma}^{2}$; at $n = 60$, $q _ {0.975}(t _ {59}) \approx 2.0010$ vs $Z _ {0.975} \approx 1.9600$). Since $\Phi$ is continuous everywhere on $ℝ$, `Definition 8.1` (Portmanteau; van der Vaart (1998, Lemma 2.2)) and `Theorem 8.6` (CMT; van der Vaart (1998, Theorem 2.3)) give: (1) $ℙ[T \gt Z _ {1-\alpha} \mid F _ {0}] \to 1 - \Phi(Z _ {1-\alpha}) = \alpha$; (2) $-T \xrightarrow{d} -Z \sim \mathrm{N}(0, 1)$, so $ℙ[T \lt Z _ {\alpha} \mid F _ {0}] = ℙ[-T \gt Z _ {1-\alpha} \mid F _ {0}] \to \alpha$; and (3) $\vert T\vert \xrightarrow{d} \vert Z\vert$, whose CDF $(2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$ is continuous at $Z _ {1-\alpha/2} \gt 0$, giving $ℙ[\vert T\vert \gt Z _ {1-\alpha/2} \mid F _ {0}] \to 2(1 - \Phi(Z _ {1-\alpha/2})) = \alpha$. Against any fixed alternative $\mu \ne \mu _ {0}$ in the corresponding rejection direction, $\vert T\vert \xrightarrow{p} +\infty$ so power ${\to 1}$ (`hansen_2022_econometrics :: Theorem 9.8`), while under Pitman local alternatives $\mu _ {n} = \mu _ {0} + h/\sqrt{n}$, $T \xrightarrow{d} \mathrm{N}(h/\sigma, 1)$ with Pitman asymptotic relative efficiency slope $1/\sigma$ (van der Vaart (1998, Theorem 14.7); van der Vaart (1998, Example 14.9); van der Vaart (1998, Example 15.8); `hansen_2022_econometrics :: Theorem 9.10`).

**Note.** The discussion before Definition 13.9 takes the limit of the upper-tail rejection probability for the studentized sample mean. Section 13.9 Asymptotic t-test. Source passage: Ch_13/Ch_13.md, lines 367-373; proof lines 339-359; manuscript p. 284.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L277-L453). Also: [`theorem_13_3_pi_asymptoticSize`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L505-L542), [`theorem_13_3_pi`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L455-L503)

---

[Next part](part_02.md)
