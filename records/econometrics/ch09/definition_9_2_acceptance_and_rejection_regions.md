[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.2 acceptance and rejection regions)

**Depends on:** Definition 9.1, Definition 9.2

**Statement.**
The decision is based on the data and so is a mapping from the sample space to the decision set. This splits the sample space into two regions $S _ {0}$ and $S _ {1}$ such that if the observed sample falls into $S _ {0}$ we accept $ℍ _ {0}$, while if the sample falls into $S _ {1}$ we reject $ℍ _ {0}$. The set $S _ {0}$ is called the **acceptance region** and the set $S _ {1}$ the **rejection** or **critical region**.

**Note (addendum).** Mathematical completion: On the $n$-observation sample space $(𝒳 _ {n}, ℬ _ {n}) = ((ℝ \times ℝ^{k})^{n}, ℬ(ℝ \times ℝ^{k})^{\otimes n})$, a non-randomized decision rule requires $S _ {1} \in ℬ _ {n}$ and $S _ {0} = 𝒳 _ {n} \setminus S _ {1} \in ℬ _ {n}$ ($S _ {0} \cap S _ {1} = \emptyset$, $S _ {0} \cup S _ {1} = 𝒳 _ {n}$) so that rejection probabilities $ℙ _ {P}^{\otimes n}(S _ {1}) = 𝔼 _ {P}^{\otimes n}[\phi _ {n}]$ are well-defined via the Borel measurable test function $\phi _ {n} := \mathbb{1} _ {S _ {1}} : 𝒳 _ {n} \to \lbrace0, 1\rbrace$.

**Note.** Section 9.2 Acceptance and Rejection. Source passage: Ch_09/Ch_09.md, lines 50-50; manuscript p. 222-223.
