[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.11

**Depends on:** Definition 4.2, Definition 4.4

**Statement.**
**Definition 4.11** The random variables $X$ and $Y$ are **statistically independent** if for all $x {\char"26} y$

$$
    F(x, y)=F _ {X}(x) F _ {Y}(y) .
$$

This is often written as $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$.

**Note (addendum).** Mathematical completion: In measure-theoretic probability (`ProbabilityTheory.IndepFun` in `Mathlib`; Bass (2024, Definition (independent sigma-fields)), Davidson (1994, Theorem 8.20), Davidson (1994, Theorem 10.21)), $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ means independence of the generated $\text{sub-}\sigma$-algebras $\sigma(X)$ and $\sigma(Y)$, i.e., $ℙ[X \in C _ {1}, Y \in C _ {2}] = ℙ[X \in C _ {1}]ℙ[Y \in C _ {2}]$ for all Borel sets $C _ {1}, C _ {2} \in ℬ(ℝ)$ —equivalently, the joint law equals the product measure $ℙ _ {X, Y} = ℙ _ {X} \otimes ℙ _ {Y}$ (`MeasureTheory.Measure.prod` in `Mathlib`; Bass (2024, Proposition 11.2)) on $ℬ(ℝ^{2})$. To deduce full Borel-set factorization from $F(x, y) = F _ {X}(x)F _ {Y}(y)$ for all $(x, y) \in ℝ^{2}$ (asserted in the following paragraph and invoked in `Theorem 4.7`), fix $y \in ℝ$ and observe that $ℒ _ {y} := \lbrace C _ {1} \in ℬ(ℝ) : ℙ[X \in C _ {1}, Y \le y] = ℙ[X \in C _ {1}]ℙ[Y \le y]\rbrace$ is a $\lambda$-system (closed under complements and countable disjoint unions) containing the $\pi$-system $\lbrace(-\infty, x] : x \in ℝ\rbrace$ generating $ℬ(ℝ)$ (Bass (2024, Proposition 2.8)), so $ℒ _ {y} = ℬ(ℝ)$ by Dynkin's $\pi\text{-}\lambda$ theorem (equivalently Bass (2024, Theorem 2.10) on the algebra of finite disjoint unions of half-open intervals); then for fixed $C _ {1} \in ℬ(ℝ)$, $ℳ _ {C _ {1}} := \lbrace C _ {2} \in ℬ(ℝ) : ℙ[X \in C _ {1}, Y \in C _ {2}] = ℙ[X \in C _ {1}]ℙ[Y \in C _ {2}]\rbrace$ is likewise a $\lambda$-system containing $\lbrace(-\infty, y] : y \in ℝ\rbrace$, giving $ℳ _ {C _ {1}} = ℬ(ℝ)$.

**Note.** The statement includes the printed independence notation. The following paragraph applies independence to events specified by sets of values of X and Y. Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 483-489; manuscript p. 89.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
