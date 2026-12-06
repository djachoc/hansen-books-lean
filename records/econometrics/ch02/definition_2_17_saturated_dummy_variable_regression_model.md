[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.17 saturated dummy variable regression model)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
If there are three dummy variables $X _ {1}, X _ {2}, X _ {3}$, then $𝔼\left[Y \mid X _ {1}, X _ {2}, X _ {3}\right]$ takes at most $2^{3}=8$ distinct values and can be written as the linear function

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}, X _ {3}\right]=\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+\beta _ {3} X _ {3}+\beta _ {4} X _ {1} X _ {2}+\beta _ {5} X _ {1} X _ {3}+\beta _ {6} X _ {2} X _ {3}+\beta _ {7 X 1} X _ {2} X _ {3}+\beta _ {8}
$$

which has eight regressors including the intercept.

In general, if there are $p$ dummy variables $X _ {1}, \ldots, X _ {p}$ then the $\mathop{\mathrm{CEF}}\nolimits 𝔼\left[Y \mid X _ {1}, X _ {2}, \ldots, X _ {p}\right]$ takes at most $2^{p}$ distinct values and can be written as a linear function of the $2^{p}$ regressors including $X _ {1}, X _ {2}, \ldots, X _ {p}$ and all cross-products. A linear regression model which includes all $2^{p}$ binary interactions is called a **saturated dummy variable regression model**. It is a complete model of the conditional expectation. In contrast, a model with no interactions equals

$$
    𝔼\left[Y \mid X _ {1}, X _ {2}, \ldots, X _ {p}\right]=\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+\cdots+\beta _ {p} X _ {p}+\beta _ {p} .
$$

This has $p+1$ coefficients instead of $2^{p}$.

**Note (printed slip).** The display for three dummy variables prints its seventh term as β with subscript “7X1” followed by X₂X₃. Read β₇X₁X₂X₃.

**Note (printed slip).** The display for the model with no interactions prints β₁X₁ + β₂X₂ + ⋯ + β_p X_p + β_p, using β_p both for the last slope and for the intercept. Read the intercept as a separate coefficient β\_{p+1}, consistent with the count of p + 1 coefficients in the next sentence.

**Note (addendum).** Mathematical completion: Complementing the two printed-slip notes, here is the general proof that *every* conditional expectation given $p$ binary variables $(X _ {1}, \ldots, X _ {p}) \in \lbrace0, 1\rbrace^{p}$ (with $𝔼\vert Y\vert \lt \infty$) has an exact $2^{p}$-term multilinear representation: let $Z := (\mathbb{1}\lbrace(X _ {1}, \ldots, X _ {p}) = s\rbrace) _ {s \in \lbrace0, 1\rbrace^{p}} \in ℝ^{2^{p}}$ collect the $2^{p}$ mutually exclusive cell indicators and let $W := (\prod _ {j \in A} X _ {j}) _ {A \subseteq \lbrace1, \ldots, p\rbrace} \in ℝ^{2^{p}}$ collect all $2^{p}$ cross-product monomials (with $\prod _ {j \in \emptyset} X _ {j} := 1$). Ordering subsets by cardinality, $\prod _ {j \in A} X _ {j} = \sum _ {s \in \lbrace0, 1\rbrace^{p} : s _ {j} = 1\mkern5mu \forall j \in A} \mathbb{1}\lbrace(X _ {1}, \ldots, X _ {p}) = s\rbrace$ expresses $W = 𝑻Z$ via a $2^{p} \times 2^{p}$ upper unitriangular matrix $𝑻$ ($\det 𝑻 = 1$), whose integer inverse (Möbius inversion on the Boolean lattice: $\mathbb{1}\lbrace X = s\rbrace = \prod _ {j=1}^{p} X _ {j}^{s _ {j}}(1 - X _ {j})^{1 - s _ {j}}$) expresses every function $m(X) = \sum _ {s \in \lbrace0, 1\rbrace^{p}} \mu _ {s}\mathbb{1}\lbrace X = s\rbrace = \boldsymbol{\mu}^{\prime}Z = (𝑻^{\prime-1}\boldsymbol{\mu})^{\prime}W$ uniquely in $W$. Furthermore, because $𝔼[ZZ^{\prime}] = \mathop{\mathrm{diag}}\nolimits(ℙ[X = s] : s \in \lbrace0, 1\rbrace^{p})$, congruence $𝔼[WW^{\prime}] = 𝑻𝔼[ZZ^{\prime}]𝑻^{\prime}$ proves that the saturated design matrix $𝔼[WW^{\prime}]$ is positive definite (`Assumption 2.1` part 3) if and only if *every* cell has positive mass, $ℙ[(X _ {1}, \ldots, X _ {p}) = s] \gt 0$ for all $s \in \lbrace0, 1\rbrace^{p}$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 866-880; manuscript p. 32-33.
