[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.22 vector norm and seminorm)

**Statement.**
Given any vector norm $\Vert 𝒂\Vert$ the **induced matrix norm** is defined as

$$
    \Vert 𝑨\Vert=\sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙\Vert=\sup _ {𝒙 \neq 0} \frac{\Vert 𝑨 𝒙\Vert}{\Vert 𝒙\Vert} .
$$

For any vector $𝒙$ by the definition of the induced norm $\Vert 𝑨 𝒙\Vert \leq\Vert 𝑨\Vert\Vert 𝒙\Vert$, a property which is called **consistent norms**.

A matrix norm which satisfies this property is called a **sub-multiplicative norm** and is a matrix form of the Schwarz inequality.

**Note (addendum).** The display defining the induced matrix norm for a general vector norm $\Vert\cdot\Vert$ (as well as the displays in Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)) writes the constraint under $\sup$ as $𝒙^{\prime}𝒙=1$, which is the Euclidean unit sphere rather than $\Vert 𝒙\Vert=1$. For a non-Euclidean vector norm $\Vert\cdot\Vert$, $\sup _ {𝒙\neq 0}\Vert 𝑨𝒙\Vert/\Vert 𝒙\Vert$ equals $\sup _ {\Vert 𝒙\Vert=1}\Vert 𝑨𝒙\Vert$, not $\sup _ {𝒙^{\prime}𝒙=1}\Vert 𝑨𝒙\Vert$ (for instance, under $\Vert\cdot\Vert _ 1$ on $ℝ^2$, $\sup _ {𝒙^{\prime}𝒙=1}\Vert 𝑰 _ 2𝒙\Vert _ 1=\sqrt{2}\neq 1$). In the sliced statement, "this property" in the sub-multiplicative-norm sentence refers to $\Vert{𝑨𝑩}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$ (the display in `Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`), not to the consistency inequality $\Vert{𝑨𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒙\Vert$.

**Note (addendum).** Mathematical completion (finiteness, attainment, and rectangular domain/codomain norms): For rectangular $𝑨 \in ℝ^{m \times k}$ ($m, k \ge 1$), the induced operator norm pairs a vector norm $\Vert\cdot\Vert _ {\alpha}$ on $ℝ^{k}$ with a vector norm $\Vert\cdot\Vert _ {\beta}$ on $ℝ^{m}$ via $\Vert 𝑨\Vert _ {\alpha \to \beta} := \sup _ {\Vert 𝒙\Vert _ {\alpha}=1}\Vert{𝑨𝒙}\Vert _ {\beta} = \sup _ {𝒙 \ne 𝟎}\frac{\Vert{𝑨𝒙}\Vert _ {\beta}}{\Vert 𝒙\Vert _ {\alpha}}$ (correcting $𝒙^{\prime}𝒙 = 1$ to $\Vert 𝒙\Vert _ {\alpha} = 1$; see addendum and Horn and Johnson (2012, Definition 5.6.1)). *Well-posedness (finiteness and attainment of* $\sup$): For any vector norm $\Vert\cdot\Vert$ on $ℝ^{k}$, triangle inequality and homogeneity give $\Vert 𝒙\Vert = \Vert\sum _ {j=1}^{k} x _ {j}𝒆 _ {j}\Vert \le (\max _ {1 \le j \le k}\Vert 𝒆 _ {j}\Vert)\Vert 𝒙\Vert _ {1}$ and $\vert\Vert 𝒙\Vert - \Vert 𝒚\Vert\vert \le \Vert 𝒙 - 𝒚\Vert$, so $\Vert\cdot\Vert$ is continuous on $ℝ^{k}$. On the compact $\ell _ {1}$-sphere $S _ {1} := \lbrace 𝒖 \in ℝ^{k} : \Vert 𝒖\Vert _ {1} = 1\rbrace$ (closed and bounded in $ℝ^{k}$), continuity and definiteness ($𝟎 \notin S _ {1} \implies \Vert 𝒖\Vert \gt 0$) yield $c _ {\ast} := \min _ {𝒖 \in S _ {1}}\Vert 𝒖\Vert \gt 0$, so $\Vert 𝒙\Vert _ {1} \le c _ {\ast}^{-1}\Vert 𝒙\Vert$ for all $𝒙 \in ℝ^{k}$. Hence $S _ {\alpha} := \lbrace 𝒙 \in ℝ^{k} : \Vert 𝒙\Vert _ {\alpha} = 1\rbrace$ is closed and bounded (compact), and the continuous function $𝒙 \mapsto \Vert{𝑨𝒙}\Vert _ {\beta}$ attains a finite maximum on $S _ {\alpha}$. Scale invariance $\frac{\Vert{𝑨𝒙}\Vert _ {\beta}}{\Vert 𝒙\Vert _ {\alpha}} = \Vert 𝑨(𝒙/\Vert 𝒙\Vert _ {\alpha})\Vert _ {\beta}$ equates the two suprema, and the consistent-norm bound $\Vert{𝑨𝒙}\Vert _ {\beta} \le \Vert 𝑨\Vert _ {\alpha \to \beta}\Vert 𝒙\Vert _ {\alpha}$ holds at $𝒙 = 𝟎$ (${0 \le 0}$) and for $𝒙 \ne 𝟎$ by multiplying $\frac{\Vert{𝑨𝒙}\Vert _ {\beta}}{\Vert 𝒙\Vert _ {\alpha}} \le \Vert 𝑨\Vert _ {\alpha \to \beta}$ by $\Vert 𝒙\Vert _ {\alpha} \gt 0$.

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1165-1169, 1177-1177, 1185-1185; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
