[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.24 cumulant generating function)

**Depends on:** Definition 2.21

**Statement.**
The **cumulant generating function** is the natural log of the moment generating function

$$
    K(t)=\log M(t) .
$$

**Note (addendum).** Mathematical completion: Since $M(t) = 𝔼[\exp(tX)] \gt 0$ at every $t \in 𝒟 _ {M} := \lbrace t \in ℝ : M(t) \lt \infty\rbrace$, $K(t) = \log M(t) \in ℝ$ is finite and well-defined on the exact effective domain $𝒟 _ {M}$, an interval containing ${0}$ with $K(0) = 0$ (`ProbabilityTheory.cgf` in Mathlib). Two structural properties make $K$ fundamental in probability theory: (1) *Convexity*: for $t _ {1}, t _ {2} \in 𝒟 _ {M}$ and $\lambda \in (0, 1)$, Hölder's inequality (Theorem 4.15; Bass (2024, Proposition 15.1)) with conjugate exponents $p = 1/\lambda$ and $q = 1/(1 - \lambda)$ gives $M(\lambda t _ {1} + (1 - \lambda)t _ {2}) = 𝔼[(e^{t _ {1}X})^{\lambda}(e^{t _ {2}X})^{1-\lambda}] \le M(t _ {1})^{\lambda}M(t _ {2})^{1-\lambda}$, whence $K(\lambda t _ {1} + (1 - \lambda)t _ {2}) \le \lambda K(t _ {1}) + (1 - \lambda)K(t _ {2})$. (2) *Additivity under independence* (`ProbabilityTheory.IndepFun.cgf_add` in Mathlib): if $X$ and $Y$ are independent (Theorem 4.6; Bass (2024, Theorem 21.10)), then for every $t \in 𝒟 _ {M _ {X}} \cap 𝒟 _ {M _ {Y}}$, $M _ {X+Y}(t) = 𝔼[e^{tX}e^{tY}] = M _ {X}(t)M _ {Y}(t) \in (0, \infty)$, so taking logarithms yields $K _ {X+Y}(t) = K _ {X}(t) + K _ {Y}(t)$, while for affine transformations $a + b X$ ($a, b \in ℝ$), $K _ {a+b X}(t) = a t + K _ {X}(b t)$.

**Note.** Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1264-1268; manuscript p. 50.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
