[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.23 vector local alternatives)

**Depends on:** Definition (9.22 local alternatives)

**Statement.**
In this section we extend the local power analysis of the previous section to the case of vector-valued alternatives. We generalize (9.17) to vector-valued $\theta _ {n}$. The local parameterization is

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.19)
$$

where $h$ is $q \times 1$.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 7.3` ($r \in C^{1}(U)$ on an open neighborhood $U \subseteq ℝ^{k}$ of $\beta _ {0} \in B _ {0}$ with $r(\beta _ {0}) = \theta _ {0}$ and full row rank $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})^{\prime}) = q \le k$), the derivative $Dr(\beta _ {0}) = 𝑹(\beta _ {0})^{\prime} : ℝ^{k} \to ℝ^{q}$ is surjective with right inverse $𝑹^{+} _ {\beta _ {0}} := 𝑹(\beta _ {0})(𝑹(\beta _ {0})^{\prime}𝑹(\beta _ {0}))^{-1}$; by the Implicit Function Theorem applied to $F(t, u) := r(\beta _ {0} + 𝑹^{+} _ {\beta _ {0}}u) - \theta _ {0} - th$ at $(0, 𝟎) \in ℝ \times ℝ^{q}$ ($\frac{\partial F}{\partial u}(0, 𝟎) = 𝑰 _ {q}$), for every $h \in ℝ^{q}$ and all sufficiently large $n$ there exists $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ ($d = 𝑹^{+} _ {\beta _ {0}}h$, so $𝑹(\beta _ {0})^{\prime}d = h$) satisfying $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ exactly.

**Note.** Section 9.23 Asymptotic Local Power, Vector Case. Source passage: Ch_09/Ch_09.md, lines 1037-1043; manuscript p. 249.
