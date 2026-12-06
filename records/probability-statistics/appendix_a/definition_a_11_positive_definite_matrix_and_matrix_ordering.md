[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.11 positive definite matrix and matrix ordering)

**Depends on:** Definition (A.11 matrix sum and scalar multiplication), Definition (A.11 positive semi-definite matrix)

**Statement.**
A $k \times k$ real symmetric square matrix $𝑨$ is **positive definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄\gt0$. This is written as $𝑨\gt0$.
If $𝑨$ and $𝑩$ are each $k \times k$, we write $𝑨 \geq 𝑩$ if $𝑨-𝑩 \geq 0$. This means that the difference between $𝑨$ and $𝑩$ is positive semi-definite. Similarly we write $𝑨\gt 𝑩$ if $𝑨-𝑩\gt0$.

**Note (addendum).** Mathematical completion: Writing $𝑨 \ge 𝑩$ or $𝑨 \gt 𝑩$ requires both $𝑨$ and $𝑩$ to be $k \times k$ *real symmetric* matrices so that $𝑨 - 𝑩$ is symmetric as required by `Definition (A.11 positive semi-definite matrix)` (`Matrix.PosDef` in `Mathlib`; Horn and Johnson (2012, Definition 7.7.1) and companion `hansen_2022_econometrics :: Definition (A.10 positive semi-definite and positive definite matrices)`). On the space of $k \times k$ real symmetric matrices, $\ge$ is the **Loewner partial order**: it is reflexive ($𝑨 - 𝑨 = 𝟎 \ge 0$), antisymmetric (if $𝑨 \ge 𝑩$ and $𝑩 \ge 𝑨$, then $𝒄^{\prime}(𝑨 - 𝑩)𝒄 = 0$ for all $𝒄 \in ℝ^{k}$, so $0 = (𝒖 + 𝒗)^{\prime}(𝑨 - 𝑩)(𝒖 + 𝒗) = 2𝒖^{\prime}(𝑨 - 𝑩)𝒗$ for all $𝒖, 𝒗 \in ℝ^{k}$, forcing $𝑨 = 𝑩$), and transitive ($𝒄^{\prime}(𝑨 - 𝑪)𝒄 = 𝒄^{\prime}(𝑨 - 𝑩)𝒄 + 𝒄^{\prime}(𝑩 - 𝑪)𝒄 \ge 0$), but is *not* a total order whenever $k \ge 2$ (e.g., $\mathop{\mathrm{diag}}\nolimits(1, 0)$ and $\mathop{\mathrm{diag}}\nolimits(0, 1)$ are incomparable since $\mathop{\mathrm{diag}}\nolimits(1, -1)$ is indefinite). By Rayleigh–Ritz (Horn and Johnson (2012, Theorem 4.2.2); `hansen_2022_econometrics :: Result (Quadratic Inequality B.18)`), any symmetric $𝑨$ satisfies $\lambda _ {\min}(𝑨)\Vert 𝒄\Vert^{2} \le 𝒄^{\prime}𝑨𝒄 \le \lambda _ {\max}(𝑨)\Vert 𝒄\Vert^{2}$, and for symmetric $𝑨 \ge 𝑩 \gt 0$, inversion reverses the Loewner order to $𝑩^{-1} \ge 𝑨^{-1} \gt 0$ (Horn and Johnson (2012, Corollary 7.7.4): congruence by $𝑩^{-1/2}$ from `Result (A.11 positive definite matrix properties)` gives $𝑴 := 𝑩^{-1/2}𝑨𝑩^{-1/2} \ge 𝑰 _ {k}$ with eigenvalues ${\ge 1}$, so $𝑴^{-1} = 𝑩^{1/2}𝑨^{-1}𝑩^{1/2} \le 𝑰 _ {k}$, and congruence by $𝑩^{-1/2}$ yields $𝑨^{-1} \le 𝑩^{-1}$).

**Note.** The paragraph immediately following cautions that $𝑨 \gt 0$ means positive definiteness rather than elementwise non-zero entries. Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 470-471; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
