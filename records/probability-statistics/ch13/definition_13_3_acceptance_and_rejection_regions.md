[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.3 acceptance and rejection regions)

**Depends on:** Definition 13.1, Definition 13.2

**Statement.**
A hypothesis test is a **decision** is based on data. The decision either **accepts** the null hypothesis or **rejects** the null hypothesis in favor of the alternative hypothesis. We can describe these two decisions as "Accept $ℍ _ {0}$" and "Reject $ℍ _ {0}$".

The decision is based on the data and so is a mapping from the sample space to the decision set. One way to view a hypothesis test is as a division of the sample space into two regions $S _ {0}$ and $S _ {1}$. If the observed sample falls into $S _ {0}$ we accept $ℍ _ {0}$, while if the sample falls into $S _ {1}$ we reject $ℍ _ {0}$. The set $S _ {0}$ is called the **acceptance region** and the set $S _ {1}$ the **rejection** or **critical region**.

**Note (addendum).** Mathematical completion: For rejection probabilities under $P _ {F}^{\otimes n}$ (`Definition 13.5`) to be well-defined, $(S _ {0}, S _ {1})$ must form a **measurable partition** of the $n$-observation sample space $𝒳^{n}$: $S _ {0} \cap S _ {1} = \emptyset$, $S _ {0} \cup S _ {1} = 𝒳^{n}$, and $S _ {1} \in ℬ(𝒳^{n})$ (hence $S _ {0} = 𝒳^{n} \setminus S _ {1} \in ℬ(𝒳^{n}){}$). Such a deterministic partition corresponds to a **non-randomized test function** $\psi = \mathbb{1} _ {S _ {1}} : 𝒳^{n} \to \lbrace0, 1\rbrace$; in general measure-theoretic testing theory (Lehmann and Romano (2005, Theorem 3.2.1); van der Vaart (1998, Section 15.1); compare `hansen_2022_econometrics :: Example (9.5 randomized test with trivial power)`), to attain exact size $\alpha$ when test statistics or likelihood ratios have atoms (`Theorem 13.1`, `Theorem 13.5`), one enlarges the class of decision rules to Borel-measurable **randomized test functions** $\psi : 𝒳^{n} \to [0, 1]$, where $\psi(x)$ is the conditional probability of rejecting $ℍ _ {0}$ given sample realization $X = x$.

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 55-57; manuscript p. 273.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
