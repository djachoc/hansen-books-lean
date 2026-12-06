[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.21 leverage)

**Depends on:** Definition (7.2 OLS sample moments)

**Statement.**
Recall the definition of leverage from (3.40) $h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i}$. These are the diagonal elements of the projection matrix $𝑷$ and appear in the formula for leave-one-out prediction errors and HC2 and HC3 covariance matrix estimators. We can show that under i.i.d. sampling the leverage values are uniformly asymptotically small.

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

**Note (addendum).** Mathematical completion: Formula (3.40) requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($\det\widehat{𝑸} _ {XX} \gt 0$, holding w.p.a. 1 when $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝑸 _ {XX} \gt 0$); for arbitrary $𝑿 \in ℝ^{n \times k}$, defining $𝑷 = 𝑿(𝑿'𝑿)^{+}𝑿'$ as the orthogonal projection onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ makes $h _ {ii} = P _ {ii} = \Vert 𝑷e _ {i}\Vert^{2}$ globally defined on $\Omega$, satisfying $0 \le h _ {ii} \le 1$ and $\sum _ {i=1}^{n} h _ {ii} = \mathop{\mathrm{rank}}\nolimits(𝑿)$ (`Theorem 3.3`, equal to $k$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$).

**Note.** Equation (3.40) supplies the diagonal projection-matrix representation. Section 7.21 Asymptotic Leverage. Source passage: Ch_07/Ch_07.md, lines 1308-1308; manuscript p. 188.
