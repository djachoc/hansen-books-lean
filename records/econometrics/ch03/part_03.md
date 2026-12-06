[Econometrics: records](../README.md) / [`ch03`](../ch03.md) / part 3 of 4

### Definition (3.15 column space and fitted projection)

**Depends on:** Definition (3.11 projection and hat matrix), Definition (3.10 stacked regression model)

**Statement.**
One way to visualize least squares fitting is as a projection operation.

Write the regressor matrix as $𝑿=\left[𝑿 _ {1} \quad 𝑿 _ {2} \quad \ldots \quad 𝑿 _ {k}\right]$ where $𝑿 _ {j}$ is the $j^{t h}$ column of $𝑿$. The range space $ℛ(𝑿)$ of $𝑿$ is the space consisting of all linear combinations of the columns $𝑿 _ {1}, 𝑿 _ {2}, \ldots, 𝑿 _ {k} . ℛ(𝑿)$ is a $k$ dimensional surface contained in $ℝ^{n}$. If $k=2$ then $ℛ(𝑿)$ is a plane. The operator $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ projects vectors onto $ℛ(𝑿)$. The fitted values $\widehat{𝒀}=𝑷 𝒀$ are the projection of $𝒀$ onto $ℛ(𝑿)$.

**Note (addendum).** Mathematical completion: For $𝑿 = [𝑿 _ {1} \cdots 𝑿 _ {k}] \in ℝ^{n \times k}$, the column (range) space $ℛ(𝑿) := \lbrace 𝑿b : b \in ℝ^{k}\rbrace \subseteq ℝ^{n}$ is a linear subspace of dimension $\dim ℛ(𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le \min(n, k)$, so $ℛ(𝑿)$ has dimension $k$ (a plane when $k = 2$) **if and only if** $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, which is also required for $𝑷 = 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$. Moreover, $\widehat{𝒀} = 𝑷𝒀 \in ℛ(𝑿)$ is the unique Euclidean metric projection of $𝒀$ onto $ℛ(𝑿)$ (`Submodule.starProjection` in `Mathlib`; Horn and Johnson (2012, Section 0.6.6)): for every $𝒘 = 𝑿b \in ℛ(𝑿)$, $(\widehat{𝒀} - 𝒘)^{\prime}(𝒀 - \widehat{𝒀}) = (\widehat{\beta} - b)^{\prime}𝑿^{\prime}\widehat{𝒆} = 0$, so $\Vert 𝒀 - 𝒘\Vert _ {2}^{2} = \Vert 𝒀 - \widehat{𝒀}\Vert _ {2}^{2} + \Vert\widehat{𝒀} - 𝒘\Vert _ {2}^{2} \gt \Vert 𝒀 - \widehat{𝒀}\Vert _ {2}^{2}$ whenever $𝒘 \ne \widehat{𝒀}$.

**Note.** Section 3.15 Projections. Source passage: Ch_03/Ch_03.md, lines 775-777; manuscript p. 77.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (3.16 partitioned regression model)

**Depends on:** Definition (3.10 stacked regression model)

**Statement.**
Partition $𝑿=\left[𝑿 _ {1} \quad 𝑿 _ {2}\right]$ and $\beta=\left(\beta _ {1}, \beta _ {2}\right)$. The regression model can be written as

$$
    𝒀=𝑿 _ {1} \beta _ {1}+𝑿 _ {2} \beta _ {2}+𝒆 . \qquad (3.31)
$$

The OLS estimator of $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$ is obtained by regression of $𝒀$ on $𝑿=\left[𝑿 _ {1} 𝑿 _ {2}\right]$ and can be written as

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝒆}=𝑿 _ {1} \widehat{\boldsymbol{\beta}} _ {1}+𝑿 _ {2} \widehat{\boldsymbol{\beta}} _ {2}+\widehat{𝒆} . \qquad (3.32)
$$

**Note (addendum).** Mathematical completion: Conformal block partitioning (`Definition (A.1 partitioned matrix)`) requires $𝑿 _ {1} \in ℝ^{n \times k _ {1}}$, $𝑿 _ {2} \in ℝ^{n \times k _ {2}}$, $\beta _ {1} \in ℝ^{k _ {1}}$, and $\beta _ {2} \in ℝ^{k _ {2}}$ with $k _ {1}, k _ {2} \ge 1$ and $k _ {1} + k _ {2} = k$ (the opening shorthand $\beta = (\beta _ {1}, \beta _ {2})$ denotes the stacked column vector $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$ written in the next sentence), and unique existence of $(\widehat{\beta} _ {1}, \widehat{\beta} _ {2})$ in (3.32) requires $n \ge k _ {1} + k _ {2}$ and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2}$.

**Note.** Section 3.16 Regression Components. Source passage: Ch_03/Ch_03.md, lines 786-796; manuscript p. 77.

---

### Theorem 3.4

**Depends on:** Definition (3.16 partitioned regression model), Theorem 3.1, Definition (3.12 annihilator matrix), Result (3.12 annihilator properties and trace), Result (3.6 moment representation of least squares), Result (A.6 partitioned matrix inverse)

**Regime.** Deterministic partitioned least squares with the inverses displayed in the two block formulas.

**Delivers.** Algebraic solutions for both blocks of the joint least squares estimator.

**Statement.**
**Theorem 3.4** The least squares estimator $\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ for (3.32) has the algebraic solution

$$
    \begin{aligned}
    & \widehat{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝒀\right)  \qquad (3.37)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widehat{\beta} _ {2}=\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝒀\right) \qquad (3.38)
    \end{aligned}
$$

where $𝑴 _ {1}$ and $𝑴 _ {2}$ are defined in (3.36) and (3.35), respectively.

**Referenced equations:**

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝒆}=𝑿 _ {1} \widehat{\boldsymbol{\beta}} _ {1}+𝑿 _ {2} \widehat{\boldsymbol{\beta}} _ {2}+\widehat{𝒆} . \qquad (3.32)
$$

$$
    \left[\begin{array}{ll}
    𝑨 _ {11} & 𝑨 _ {12} \cr
    𝑨 _ {21} & 𝑨 _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
    𝑨^{11} & 𝑨^{12} \cr
    𝑨^{21} & 𝑨^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    𝑨 _ {11 \cdot 2}^{-1} & -𝑨 _ {11 \cdot 2}^{-1} 𝑨 _ {12} 𝑨 _ {22}^{-1} \cr
    -𝑨 _ {22 \cdot 1}^{-1} 𝑨 _ {21} 𝑨 _ {11}^{-1} & 𝑨 _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (\text{A.3})
$$

**Proof.**
We are interested in algebraic expressions for $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$.

Let's first focus on $\widehat{\beta} _ {1}$. The least squares estimator by definition is found by the joint minimization

$$
    \left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)=\underset{\beta _ {1}, \beta _ {2}}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits\left(\beta _ {1}, \beta _ {2}\right) \qquad (3.33)
$$

where

$$
    \mathop{\mathrm{SSE}}\nolimits\left(\beta _ {1}, \beta _ {2}\right)=\left(𝒀-𝑿 _ {1} \beta _ {1}-𝑿 _ {2} \beta _ {2}\right)^{\prime}\left(𝒀-𝑿 _ {1} \beta _ {1}-𝑿 _ {2} \beta _ {2}\right) .
$$

An equivalent expression for $\widehat{\beta} _ {1}$ can be obtained by concentration (nested minimization). The solution (3.33) can be written as

$$
    \widehat{\beta} _ {1}=\underset{\beta _ {1}}{\mathop{\mathrm{argmin}}\nolimits}\left(\min _ {\beta _ {2}} \mathop{\mathrm{SSE}}\nolimits\left(\beta _ {1}, \beta _ {2}\right)\right) . \qquad (3.34)
$$

The inner expression $\min _ {\beta _ {2}} \mathop{\mathrm{SSE}}\nolimits\left(\beta _ {1}, \beta _ {2}\right)$ minimizes over $\beta _ {2}$ while holding $\beta _ {1}$ fixed. It is the lowest possible sum of squared errors given $\beta _ {1}$. The outer minimization argmin ${\rule{0pt}{1ex}} _ {\beta _ {1}}$ finds the coefficient $\beta _ {1}$ which minimizes the "lowest possible sum of squared errors given $\beta _ {1}$ ". This means that $\widehat{\beta} _ {1}$ as defined in (3.33) and (3.34) are algebraically identical.

Examine the inner minimization problem in (3.34). This is simply the least squares regression of $𝒀-𝑿 _ {1} \beta _ {1}$ on $𝑿 _ {2}$. This has solution

$$
    \underset{\beta _ {2}}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits\left(\beta _ {1}, \beta _ {2}\right)=\left(𝑿 _ {2}^{\prime} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime}\left(𝒀-𝑿 _ {1} \beta _ {1}\right)\right)
$$

with residuals

$$
    \begin{aligned}
    𝒀-𝑿 _ {1} \beta _ {1}-𝑿 _ {2}\left(𝑿 _ {2}^{\prime} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime}\left(𝒀-𝑿 _ {1} \beta _ {1}\right)\right) & =\left(𝑴 _ {2} 𝒀-𝑴 _ {2} 𝑿 _ {1} \beta _ {1}\right) \cr
    & =𝑴 _ {2}\left(𝒀-𝑿 _ {1} \beta _ {1}\right)
    \end{aligned}
$$

where

$$
    𝑴 _ {2}=𝑰 _ {n}-𝑿 _ {2}\left(𝑿 _ {2}^{\prime} 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime} \qquad (3.35)
$$

is the annihilator matrix for $𝑿 _ {2}$. This means that the inner minimization problem (3.34) has minimized value

$$
    \begin{aligned}
    \min _ {\beta _ {2}} \mathop{\mathrm{SSE}}\nolimits\left(\beta _ {1}, \beta _ {2}\right) & =\left(𝒀-𝑿 _ {1} \beta _ {1}\right)^{\prime} 𝑴 _ {2} 𝑴 _ {2}\left(𝒀-𝑿 _ {1} \beta _ {1}\right) \cr
    & =\left(𝒀-𝑿 _ {1} \beta _ {1}\right)^{\prime} 𝑴 _ {2}\left(𝒀-𝑿 _ {1} \beta _ {1}\right)
    \end{aligned}
$$

where the second equality holds because $𝑴 _ {2}$ is idempotent. Substituting this into (3.34) we find

$$
    \begin{aligned}
    \widehat{\beta} _ {1} & =\underset{\beta _ {1}}{\mathop{\mathrm{argmin}}\nolimits}\left(𝒀-𝑿 _ {1} \beta _ {1}\right)^{\prime} 𝑴 _ {2}\left(𝒀-𝑿 _ {1} \beta _ {1}\right) \cr
    & =\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝒀\right) .
    \end{aligned}
$$

By a similar argument we find

$$
    \widehat{\beta} _ {2}=\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝒀\right)
$$

where

$$
    𝑴 _ {1}=𝑰 _ {n}-𝑿 _ {1}\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime} \qquad (3.36)
$$

is the annihilator matrix for $𝑿 _ {1}$.

An alternative proof of Theorem 3.4 uses an algebraic argument based on the population calculations from Section 2.22. Since this is a classic derivation we present it here for completeness.

Partition $\widehat{𝑸} _ {X X}$ as

$$
    \widehat{𝑸} _ {X X}=\left[\begin{array}{ll}
    \widehat{𝑸} _ {11} & \widehat{𝑸} _ {12} \cr
    \widehat{𝑸} _ {21} & \widehat{𝑸} _ {22}
    \end{array}\right]=\left[\begin{array}{cc}
    \frac{1}{n} 𝑿 _ {1}^{\prime} 𝑿 _ {1} & \frac{1}{n} 𝑿 _ {1}^{\prime} 𝑿 _ {2} \cr
    \frac{1}{n} 𝑿 _ {2}^{\prime} 𝑿 _ {1} & \frac{1}{n} 𝑿 _ {2}^{\prime} 𝑿 _ {2}
    \end{array}\right]
$$

and similarly $\widehat{𝑸} _ {X Y}$ as

$$
    \widehat{𝑸} _ {X Y}=\left[\begin{array}{l}
    \widehat{𝑸} _ {1 Y} \cr
    \widehat{𝑸} _ {2 Y}
    \end{array}\right]=\left[\begin{array}{c}
    \frac{1}{n} 𝑿 _ {1}^{\prime} 𝒀 \cr
    \frac{1}{n} 𝑿 _ {2}^{\prime} 𝒀
    \end{array}\right] .
$$

By the partitioned matrix inversion formula (A.3)

$$
    \widehat{𝑸} _ {X X}^{-1}=\left[\begin{array}{ll}
    \widehat{𝑸} _ {11} & \widehat{𝑸} _ {12} \cr
    \widehat{𝑸} _ {21} & \widehat{𝑸} _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{cc}
    \widehat{𝑸}^{11} & \widehat{𝑸}^{12} \cr
    \widehat{𝑸}^{21} & \widehat{𝑸}^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    \widehat{𝑸} _ {11 \cdot 2}^{-1} & -\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \cr
    -\widehat{𝑸} _ {22 \cdot 1}^{-1} \widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} & \widehat{𝑸} _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (3.39)
$$

where $\widehat{𝑸} _ {11 \cdot 2}=\widehat{𝑸} _ {11}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {21}$ and $\widehat{𝑸} _ {22 \cdot 1}=\widehat{𝑸} _ {22}-\widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {12}$. Thus

$$
    \begin{aligned}
    \widehat{\beta} & =\binom{\widehat{\beta} _ {1}}{\widehat{\beta} _ {2}} \cr
    & =\left[\begin{array}{cc}
    \widehat{𝑸} _ {11 \cdot 2}^{-1} & -\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \cr
    -\widehat{𝑸} _ {22 \cdot 1}^{-1} \widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} & \widehat{𝑸} _ {22 \cdot 1}^{-1}
    \end{array}\right]\left[\begin{array}{c}
    \widehat{𝑸} _ {1 Y} \cr
    \widehat{𝑸} _ {2 Y}
    \end{array}\right] \cr
    & =\binom{\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {1 Y \cdot 2}}{\widehat{𝑸} _ {22 \cdot 1}^{-1} \widehat{𝑸} _ {2 Y \cdot 1}} .
    \end{aligned}
$$

Now

$$
    \begin{aligned}
    \widehat{𝑸} _ {11 \cdot 2} & =\widehat{𝑸} _ {11}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {21} \cr
    & =\frac{1}{n} 𝑿 _ {1}^{\prime} 𝑿 _ {1}-\frac{1}{n} 𝑿 _ {1}^{\prime} 𝑿 _ {2}\left(\frac{1}{n} 𝑿 _ {2}^{\prime} 𝑿 _ {2}\right)^{-1} \frac{1}{n} 𝑿 _ {2}^{\prime} 𝑿 _ {1} \cr
    & =\frac{1}{n} 𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝑿 _ {1}
    \end{aligned}
$$

and

$$
    \begin{aligned}
    \widehat{𝑸} _ {1 y \cdot 2} & =\widehat{𝑸} _ {1 Y}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {2 Y} \cr
    & =\frac{1}{n} 𝑿 _ {1}^{\prime} 𝒀-\frac{1}{n} 𝑿 _ {1}^{\prime} 𝑿 _ {2}\left(\frac{1}{n} 𝑿 _ {2}^{\prime} 𝑿 _ {2}\right)^{-1} \frac{1}{n} 𝑿 _ {2}^{\prime} 𝒀 \cr
    & =\frac{1}{n} 𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝒀 .
    \end{aligned}
$$

Equation (3.38) follows.

Similarly to the calculation for $\widehat{𝑸} _ {11 \cdot 2}$ and $\widehat{𝑸} _ {1 Y \cdot 2}$ you can show that $\widehat{𝑸} _ {2 Y \cdot 1}=\frac{1}{n} 𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝒀$ and $\widehat{𝑸} _ {22 \cdot 1}=$ $\frac{1}{n} 𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}$. This establishes (3.37). Together, this is Theorem 3.4.

**Note (printed slip).** In the alternative derivation (Section 3.17) the display introduced by “and” prints its left-hand side with the subscript 1y·2, a lowercase y. It is the same quantity as the one written with subscript 1Y·2 in the display before it and in the sentence after it; read a capital Y.

**Note (printed slip).** In the alternative derivation (Section 3.17) the text says “Equation (3.38) follows” after computing the two quantities with subscripts 11·2 and 1Y·2. Those give the formula for the first coefficient block (the estimator of β₁), which the theorem numbers (3.37); read (3.37). The next cross-reference is interchanged in the same way.

**Note (printed slip).** In the alternative derivation (Section 3.17) the closing sentence says of the quantities with subscripts 2Y·1 and 22·1: “This establishes (3.37).” Those give the formula for the second coefficient block (the estimator of β₂), which the theorem numbers (3.38); read (3.38).

**Note (addendum).** Mathematical completion (Schur-complement rank equivalence and audit of concentration and partitioned-inverse proofs): Let $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}] \in ℝ^{n \times (k _ {1}+k _ {2})}$ ($n \ge k _ {1} + k _ {2}$, $k _ {1}, k _ {2} \ge 1$). (1) *Exact Schur-complement positive-definiteness and rank equivalence* (Horn and Johnson (2012, Section 0.8.5)): By `Theorem 3.1`, $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2} \iff 𝑿^{\prime}𝑿 \gt 0$. If $𝑿^{\prime}𝑿 \gt 0$, testing $(v _ {1}^{\prime}, 𝟎^{\prime})^{\prime}$ gives $𝑿 _ {1}^{\prime}𝑿 _ {1} \gt 0$; conversely, whenever $𝑿 _ {1}^{\prime}𝑿 _ {1} \gt 0$, the nonsingular upper-unitriangular matrix $𝑼 _ {1} := \bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\mkern4mu \substack{-(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑿 _ {2}\cr 𝑰 _ {k _ {2}}}\bigr]$ satisfies $𝑼 _ {1}^{\prime}(𝑿^{\prime}𝑿)𝑼 _ {1} = \mathop{\mathrm{diag}}\nolimits(𝑿 _ {1}^{\prime}𝑿 _ {1},\thinspace 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})$, so $𝑿^{\prime}𝑿 \gt 0 \iff (𝑿 _ {1}^{\prime}𝑿 _ {1} \gt 0 \text{ and } 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} \gt 0) \iff (𝑿 _ {2}^{\prime}𝑿 _ {2} \gt 0 \text{ and } 𝑿 _ {1}^{\prime}𝑴 _ {2}𝑿 _ {1} \gt 0)$ by interchanging ${1 \leftrightarrow 2}$ (noting $𝑿 _ {1}^{\prime}𝑿 _ {1} \gt 0$ and $𝑿 _ {2}^{\prime}𝑿 _ {2} \gt 0$ alone do not suffice: if $𝑿 _ {1} = 𝑿 _ {2} = 𝟏 _ {n}$, both equal $n \gt 0$ while $𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} = 0$ is singular). (2) *Audit of the two proofs*: Under $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2}$, in Section 3.16's concentration proof, for each fixed $\beta _ {1} \in ℝ^{k _ {1}}$, `Theorem 3.1` with $𝑿 _ {2}^{\prime}𝑿 _ {2} \gt 0$ gives the unique inner minimizer $\widehat{\beta} _ {2}(\beta _ {1}) = (𝑿 _ {2}^{\prime}𝑿 _ {2})^{-1}𝑿 _ {2}^{\prime}(𝒀 - 𝑿 _ {1}\beta _ {1})$ and concentrated objective $\mathop{\mathrm{SSE}}\nolimits(\beta _ {1}, \widehat{\beta} _ {2}(\beta _ {1})) = \Vert 𝑴 _ {2}𝒀 - (𝑴 _ {2}𝑿 _ {1})\beta _ {1}\Vert _ {2}^{2}$ (using both $𝑴 _ {2}^{\prime} = 𝑴 _ {2}$ and $𝑴 _ {2}^{2} = 𝑴 _ {2}$), whose unique minimizer over $\beta _ {1}$ under $(𝑴 _ {2}𝑿 _ {1})^{\prime}(𝑴 _ {2}𝑿 _ {1}) = 𝑿 _ {1}^{\prime}𝑴 _ {2}𝑿 _ {1} \gt 0$ is (3.37), whence $(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}(\widehat{\beta} _ {1}))$ uniquely minimizes $\mathop{\mathrm{SSE}}\nolimits(\beta _ {1}, \beta _ {2})$ jointly; in Section 3.17's partitioned-inverse proof (`Result (A.6 partitioned matrix inverse)`), factoring $\widehat{𝑸} _ {11\cdot 2}^{-1}\widehat{𝑸} _ {1Y} - \widehat{𝑸} _ {11\cdot 2}^{-1}\widehat{𝑸} _ {12}\widehat{𝑸} _ {22}^{-1}\widehat{𝑸} _ {2Y} = \widehat{𝑸} _ {11\cdot 2}^{-1}\widehat{𝑸} _ {1Y\cdot 2}$ with $\widehat{𝑸} _ {1Y\cdot 2} := \widehat{𝑸} _ {1Y} - \widehat{𝑸} _ {12}\widehat{𝑸} _ {22}^{-1}\widehat{𝑸} _ {2Y} = n^{-1}𝑿 _ {1}^{\prime}𝑴 _ {2}𝒀$ (and symmetrically $\widehat{𝑸} _ {2Y\cdot 1} := \widehat{𝑸} _ {2Y} - \widehat{𝑸} _ {21}\widehat{𝑸} _ {11}^{-1}\widehat{𝑸} _ {1Y} = n^{-1}𝑿 _ {2}^{\prime}𝑴 _ {1}𝒀$) and cancelling $n^{-1}$ yields (3.37) and (3.38) (see printed-slip notes).

**Note.** Section 3.16 concentrates the objective. Section 3.17 gives the alternative derivation using the partitioned inverse, through its concluding reference to the theorem. Section 3.16 Regression Components. Source passage: Ch_03/Ch_03.md, lines 873-887; proof lines 798-871, 891-970; manuscript p. 79.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L821-L905). Also: [`theorem_3_4_posDef_iff_swap`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L907-L937)

---

### Theorem 3.5

**Depends on:** Definition (3.16 partitioned regression model), Theorem 3.4, Result (3.12 residuals as transformed errors), Result (3.12 annihilator properties and trace)

**Regime.** Deterministic partitioned regression with the least squares inverses used in Theorem 3.4.

**Delivers.** The regression of residualized outcomes on residualized regressors gives the second coefficient block and the full regression residuals.

**Statement.**
**Theorem 3.5 Frisch-Waugh-Lovell (FWL)**

In the model (3.31), the OLS estimator of $\beta _ {2}$ and the OLS residuals $\widehat{𝒆}$ may be computed by either the OLS regression (3.32) or via the following algorithm:

1. Regress $𝒀$ on $𝑿 _ {1}$, obtain residuals $\widetilde{𝒆} _ {1}$;
2. Regress $𝑿 _ {2}$ on $𝑿 _ {1}$, obtain residuals $\widetilde{𝑿} _ {2}$;
3. Regress $\widetilde{𝒆} _ {1}$ on $\widetilde{𝑿} _ {2}$, obtain OLS estimates $\widehat{\beta} _ {2}$ and residuals $\widehat{𝒆}$.

**Referenced equations:**

$$
    𝒀=𝑿 _ {1} \beta _ {1}+𝑿 _ {2} \beta _ {2}+𝒆 . \qquad (3.31)
$$

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝒆}=𝑿 _ {1} \widehat{\boldsymbol{\beta}} _ {1}+𝑿 _ {2} \widehat{\boldsymbol{\beta}} _ {2}+\widehat{𝒆} . \qquad (3.32)
$$

$$
    \begin{aligned}
    & \widehat{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime} 𝑴 _ {2} 𝒀\right)  \qquad (3.37)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widehat{\beta} _ {2}=\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝒀\right) \qquad (3.38)
    \end{aligned}
$$

**Proof.**
As first recognized by Frisch and Waugh (1933) and extended by Lovell (1963), expressions (3.37) and (3.38) can be used to show that the least squares estimators $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ can be found by a two-step regression procedure.

Take (3.38). Since $𝑴 _ {1}$ is idempotent, $𝑴 _ {1}=𝑴 _ {1} 𝑴 _ {1}$ and thus

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝒀\right) \cr
    & =\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑴 _ {1} 𝒀\right) \cr
    & =\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1}\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝒆} _ {1}\right)
    \end{aligned}
$$

where $\widetilde{𝑿} _ {2}=𝑴 _ {1} 𝑿 _ {2}$ and $\widetilde{𝒆} _ {1}=𝑴 _ {1} 𝒀$.

Thus the coefficient estimator $\widehat{\beta} _ {2}$ is algebraically equal to the least squares regression of $\widetilde{𝒆} _ {1}$ on $\widetilde{𝑿} _ {2}$. Notice that these two are $𝒀$ and $𝑿 _ {2}$, respectively, premultiplied by $𝑴 _ {1}$. But we know that pre-multiplication by $𝑴 _ {1}$ creates least squares residuals. Therefore $\widetilde{𝒆} _ {1}$ is simply the least squares residual from a regression of $𝒀$ on $𝑿 _ {1}$, and the columns of $\widetilde{𝑿} _ {2}$ are the least squares residuals from the regressions of the columns of $𝑿 _ {2}$ on $𝑿 _ {1}$.

We have proven the following theorem.

**Note (addendum).** Mathematical completion (rank equivalence, omitted proof of residual equality $\widehat{𝒆} = \widetilde{𝒆}$, and partial-residualization caveat): Provenance: Frisch and Waugh (1933) and Lovell (1963, Theorem 4.1). Assume $n \ge k _ {1} + k _ {2}$ ($k _ {1}, k _ {2} \ge 1$) and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2}$, which by `Theorem 3.4` (Horn and Johnson (2012, Section 0.8.5)) holds **if and only if** $𝑿 _ {1}^{\prime}𝑿 _ {1} \gt 0$ (making Steps 1–2 and $𝑴 _ {1} = 𝑰 _ {n} - 𝑷 _ {1}$ well-defined, where $\widetilde{𝑿} _ {2} = 𝑴 _ {1}𝑿 _ {2} = 𝑿 _ {2} - 𝑿 _ {1}(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑿 _ {2}$ collects the columnwise OLS residuals of $𝑿 _ {2}$ on $𝑿 _ {1}$) **and** $\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2} = 𝑿 _ {2}^{\prime}𝑴 _ {1}^{\prime}𝑴 _ {1}𝑿 _ {2} = 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} \gt 0$ (making Step 3 uniquely well-defined, using both $𝑴 _ {1}^{\prime} = 𝑴 _ {1}$ and $𝑴 _ {1}^{2} = 𝑴 _ {1}$). *Omitted proof of residual identity*: Let $\widetilde{𝒆} := \widetilde{𝒆} _ {1} - \widetilde{𝑿} _ {2}\widehat{\beta} _ {2} = 𝑴 _ {1}𝒀 - 𝑴 _ {1}𝑿 _ {2}\widehat{\beta} _ {2} = 𝑴 _ {1}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2})$ be the OLS residual vector from Step 3, and let $\widehat{𝒆} := 𝒀 - 𝑿 _ {1}\widehat{\beta} _ {1} - 𝑿 _ {2}\widehat{\beta} _ {2}$ be the full-regression OLS residual vector from (3.32). The first block of full-regression normal equations $𝑿 _ {1}^{\prime}\widehat{𝒆} = 𝟎 _ {k _ {1}}$ (`Theorem 3.2`) gives $𝑿 _ {1}^{\prime}𝑿 _ {1}\widehat{\beta} _ {1} = 𝑿 _ {1}^{\prime}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2})$, so $\widehat{\beta} _ {1} = (𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2})$; substituting this into $\widehat{𝒆}$ yields $\widehat{𝒆} = (𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2}) - 𝑷 _ {1}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2}) = 𝑴 _ {1}(𝒀 - 𝑿 _ {2}\widehat{\beta} _ {2}) = \widetilde{𝒆}$ identically (equivalently, since $𝑿 _ {1}^{\prime}\widetilde{𝑿} _ {2} = 𝑿 _ {1}^{\prime}𝑴 _ {1}𝑿 _ {2} = 𝟎$, $𝑷 _ {[𝑿 _ {1},𝑿 _ {2}]} = 𝑷 _ {1} + 𝑷 _ {\widetilde{𝑿} _ {2}}$ and $𝑴 = 𝑴 _ {1} - 𝑷 _ {\widetilde{𝑿} _ {2}} = (𝑰 _ {n} - 𝑷 _ {\widetilde{𝑿} _ {2}})𝑴 _ {1}$; cf. Magnus and Neudecker (2019, Theorem 2.8)). *Partial-residualization caveat*: If one regresses unresidualized $𝒀$ (rather than $\widetilde{𝒆} _ {1} = 𝑴 _ {1}𝒀$) on $\widetilde{𝑿} _ {2}$, the slope estimate is **still equal** to $\widehat{\beta} _ {2}$ because $\widetilde{𝑿} _ {2}^{\prime}𝒀 = 𝑿 _ {2}^{\prime}𝑴 _ {1}^{\prime}𝒀 = 𝑿 _ {2}^{\prime}𝑴 _ {1}^{2}𝒀 = \widetilde{𝑿} _ {2}^{\prime}\widetilde{𝒆} _ {1}$, **but the residuals differ**: $𝒀 - \widetilde{𝑿} _ {2}\widehat{\beta} _ {2} = (𝑷 _ {1}𝒀 + \widetilde{𝒆} _ {1}) - \widetilde{𝑿} _ {2}\widehat{\beta} _ {2} = \widehat{𝒆} + 𝑷 _ {1}𝒀 \ne \widehat{𝒆}$ whenever $𝑷 _ {1}𝒀 \ne 𝟎 _ {n}$ (inflating the residual sum of squares to $\Vert\widehat{𝒆}\Vert _ {2}^{2} + \Vert 𝑷 _ {1}𝒀\Vert _ {2}^{2}$ since $𝑷 _ {1}^{\prime}\widehat{𝒆} = 𝟎 _ {n}$), distorting standard errors unless $𝒀$ is also residualized and degrees of freedom are set to $n - k _ {1} - k _ {2}$ rather than $n - k _ {2}$.

**Note.** The argument immediately before the theorem rewrites the coefficient formula using the idempotent annihilator and identifies the two residualized variables. It establishes the coefficient claim; the statement that step 3 also returns the residuals of the full regression is not argued in the text. Section 3.18 Residual Regression. Source passage: Ch_03/Ch_03.md, lines 992-998; proof lines 974-990; manuscript p. 80.

**Note (references).** (1) Frisch, Ragnar and Frederick V. Waugh (1933): “Partial time regressions as compared with individual trends,” *Econometrica*, 1, 387-401. · [DOI 10.2307/1907330](https://doi.org/10.2307/1907330) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Lovell, Michael C. (1963): “Seasonal adjustment of economic time series,” *Journal of the American Statistical Association*, 58, 993-1010. · [DOI 10.1080/01621459.1963.10480682](https://doi.org/10.1080/01621459.1963.10480682) (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L939-L989)

---

### Definition (3.19 leverage value)

**Depends on:** Definition (3.11 projection and hat matrix)

**Statement.**
The **leverage** values for the regressor matrix $𝑿$ are the diagonal elements of the projection matrix $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$. There are $n$ leverage values, and are typically written as $h _ {i i}$ for $i=1, \ldots, n$. Since

$$
    𝑷=\left(\begin{array}{c}
    X _ {1}^{\prime} \cr
    X _ {2}^{\prime} \cr
    \vdots \cr
    X _ {n}^{\prime}
    \end{array}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\begin{array}{llll}
    X _ {1} & X _ {2} & \cdots & X _ {n}
    \end{array}\right)
$$

they are

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

The leverage value $h _ {i i}$ is a normalized length of the observed regressor vector $X _ {i}$. They appear frequently in the algebraic and statistical analysis of least squares regression, including leave-one-out regression, influential observations, robust covariance matrix estimation, and cross-validation.

**Note (addendum).** Mathematical completion: Formula (3.40) $h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = (𝑷) _ {ii}$ requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (extending to $h _ {i i} = (𝑿𝑿^{-}) _ {i i}$ when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$). Because $𝑷$ is invariant under nonsingular reparameterizations $𝒁 = 𝑿𝑪$ (`Definition (3.11 projection and hat matrix)`), every leverage value $h _ {i i}$ depends only on $\mathop{\mathrm{col}}\nolimits(𝑿)$ and equals $\frac{\partial \widehat{Y} _ {i}}{\partial Y _ {i}}$, the exact marginal weight observation $i$ places on its own outcome $Y _ {i}$ in $\widehat{Y} _ {i} = \sum _ {j=1}^{n} P _ {ij}Y _ {j}$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1018-1037; manuscript p. 81.

---

### Theorem 3.6

**Depends on:** Definition (3.19 leverage value), Theorem 3.3, Result (Quadratic Inequality B.18)

**Regime.** Deterministic regressor projection with the indicated inverse. The lower bound of one over n additionally assumes an intercept.

**Delivers.** Bounds on individual leverage values and their sum equal to the number of regressors.

**Statement.**
**Theorem 3.6**

1. $0 \leq h _ {i i} \leq 1$.
2. $h _ {i i} \geq 1 / n$ if $X$ includes an intercept.
3. $\sum _ {i=1}^{n} h _ {i i}=k$.

**Referenced equations:**

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Proof.**
We now prove Theorem 3.6. For part 1 let $s _ {i}$ be an $n \times 1$ unit vector with a 1 in the $i^{t h}$ place and zeros elsewhere so that $h _ {i i}=s _ {i}^{\prime} 𝑷 s _ {i}$. Then applying the Quadratic Inequality (B.18) and Theorem 3.3.4,

$$
    h _ {i i}=s _ {i}^{\prime} 𝑷 s _ {i} \leq s _ {i}^{\prime} s _ {i} \lambda _ {\max }(𝑷)=1
$$

as claimed.

For part 2 partition $X _ {i}=\left(1, Z _ {i}^{\prime}\right)^{\prime}$. Without loss of generality we can replace $Z _ {i}$ with the demeaned values $Z _ {i}^{\ast}=Z _ {i}-\bar{Z}$. Then since $Z _ {i}^{\ast}$ and the intercept are orthgonal

$$
    \begin{aligned}
    h _ {i i} & =\left(1, Z _ {i}^{\ast \prime}\right)\left[\begin{array}{cc}
    n & 0 \cr
    0 & 𝒁^{\ast \prime} 𝒁^{\ast}
    \end{array}\right]^{-1}\binom{1}{Z _ {i}^{\ast}} \cr
    & =\frac{1}{n}+Z _ {i}^{\ast \prime}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} Z _ {i}^{\ast} \geq \frac{1}{n} .
    \end{aligned}
$$

For part 3, $\sum _ {i=1}^{n} h _ {i i}=\mathop{\mathrm{tr}}\nolimits 𝑷=k$ where the second equality is Theorem 3.3.3.

**Note (addendum).** Mathematical completion (complete proof of $0 \le h _ {ii} \le 1$, boundary characterizations $h _ {ii} \in \lbrace0, 1\rbrace$, and rigorous intercept lower bound): Assume $n \ge k \ge 1$ and $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. (1) *Complete proof of Part 1 and boundary cases*: While the printed proof establishes only $h _ {ii} \le 1$ (using $\Vert 𝑷\Vert _ {2} = \lambda _ {\max}(𝑷) = 1$ since $k \ge 1$ in `Result (Quadratic Inequality B.18)`), both bounds follow directly from symmetry $𝑷^{\prime} = 𝑷$ and idempotence $𝑷^{2} = 𝑷$ (`Theorem 3.3`): letting $s _ {i} \in ℝ^{n}$ be the $i$-th standard basis vector and $P _ {ij} = s _ {i}^{\prime}𝑷s _ {j}$, we have $h _ {ii} = s _ {i}^{\prime}𝑷s _ {i} = s _ {i}^{\prime}𝑷^{\prime}𝑷s _ {i} = \Vert 𝑷s _ {i}\Vert _ {2}^{2} = \sum _ {j=1}^{n} P _ {ji}^{2} = h _ {ii}^{2} + \sum _ {j \ne i} P _ {ij}^{2}$. Immediately $h _ {ii} = \Vert 𝑷s _ {i}\Vert _ {2}^{2} \ge 0$ (with $h _ {ii} = 0 \iff X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = 0 \iff X _ {i} = 𝟎 _ {k}$ since $(𝑿^{\prime}𝑿)^{-1} \gt 0$), and $h _ {ii}(1 - h _ {ii}) = h _ {ii} - h _ {ii}^{2} = \sum _ {j \ne i} P _ {ij}^{2} \ge 0$ implies $h _ {ii} \le 1$; furthermore, $h _ {ii} = 1 \iff (P _ {ii} = 1 \text{ and } P _ {ij} = P _ {ji} = 0\nobreakspace\forall j \ne i) \iff 𝑷s _ {i} = s _ {i} \iff s _ {i} \in \mathop{\mathrm{col}}\nolimits(𝑿)$, which forces $\widehat{Y} _ {i} = \sum _ {j=1}^{n} P _ {ij}Y _ {j} = Y _ {i}$ and $\widehat{e} _ {i} = Y _ {i} - \widehat{Y} _ {i} = 0$ identically for **every** $𝒀 \in ℝ^{n}$! (2) *Rigorous justification of Part 2*: If $𝑿$ includes an intercept, permute columns if needed so $X _ {i} = (1, X _ {2i}^{\prime})^{\prime}$ (at $k = 1$, $X _ {i} = 1$ gives $h _ {i i} = 1/n$ directly). For $k \ge 2$, define the nonsingular matrix $𝑪 := \bigl[\substack{1\cr 𝟎 _ {k-1}}\mkern4mu \substack{-\bar{X} _ {2}^{\prime}\cr 𝑰 _ {k-1}}\bigr] \in ℝ^{k \times k}$ ($\det 𝑪 = 1$), so $𝑿^{\ast} := 𝑿𝑪 = [𝟏 _ {n}\mkern5mu \widetilde{𝑿} _ {2}]$ has rows $(1, (X _ {2i} - \bar{X} _ {2})^{\prime})$ with $\mathop{\mathrm{rank}}\nolimits(\widetilde{𝑿} _ {2}) = k - 1$ (`Result (3.9 least squares with demeaned regressors)`) and preserves $𝑿^{\ast}(𝑿^{\ast\prime}𝑿^{\ast})^{-1}𝑿^{\ast\prime} = 𝑷$ identically (`Definition (3.11 projection and hat matrix)`). Because $𝟏 _ {n}^{\prime}\widetilde{𝑿} _ {2} = 𝟎 _ {k-1}^{\prime}$, $𝑿^{\ast\prime}𝑿^{\ast} = \mathop{\mathrm{diag}}\nolimits(n, \widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})$, yielding the exact Mahalanobis decomposition $h _ {ii} = \frac{1}{n} + (X _ {2i} - \bar{X} _ {2})^{\prime}(\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})^{-1}(X _ {2i} - \bar{X} _ {2}) \ge \frac{1}{n}$, with equality $h _ {i i} = 1/n$ if and only if $X _ {2i} = \bar{X} _ {2}$ (more generally, whenever $𝟏 _ {n} = 𝑿c \in \mathop{\mathrm{col}}\nolimits(𝑿)$, `Result (Schwarz Inequality B.12)` gives $1 = (X _ {i}^{\prime}c)^{2} \le (X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i})(c^{\prime}𝑿^{\prime}𝑿c) = n h _ {ii}$, so $h _ {ii} \ge 1/n$).

**Note.** After the wage illustration, Section 3.19 proves each item, ending with the trace calculation. Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1041-1045; proof lines 1063-1083; manuscript p. 82.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1329-L1358). Also: [`theorem_3_6_boundary`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1360-L1406)

---

[Previous part](part_02.md) · [Next part](part_04.md)
