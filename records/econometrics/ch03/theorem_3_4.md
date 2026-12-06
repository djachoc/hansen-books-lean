[Econometrics: records](../README.md) / [`ch03`](README.md)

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
