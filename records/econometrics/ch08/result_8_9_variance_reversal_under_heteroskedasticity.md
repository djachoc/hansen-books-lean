[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.9 variance reversal under heteroskedasticity)

**Depends on:** Result (8.9 exclusion restriction variances), Exercise 8.17, Example (8.9 heteroskedastic exclusion restriction)

**Regime.** Valid exclusion restriction under conditional heteroskedasticity, with the specific regressor and error moments in Section 7.4

**Delivers.** An example where CLS has larger asymptotic variance than unrestricted least squares and EMD has the smallest variance.

**Statement.**
The CLS estimator can have a larger asymptotic variance than the unconstrained least squares estimator.

**Proof.**
To see this let's use the simple heteroskedastic example from Section 7.4. In that example, $Q _ {11}=Q _ {22}=1, Q _ {12}=\frac{1}{2}, \Omega _ {11}=\Omega _ {22}=1$, and $\Omega _ {12}=\frac{7}{8}$. We can calculate (see Exercise 8.17) that $Q _ {11 \cdot 2}=\frac{3}{4}$ and

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=\frac{2}{3}  \qquad (8.32)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=1  \qquad (8.33)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=\frac{5}{8} . \qquad (8.34)
    \end{aligned}
$$

Thus the CLS estimator $\widetilde{\beta} _ {1}$ has a larger variance than the unrestricted least squares estimator $\widehat{\beta} _ {1}$! The minimum distance estimator has the smallest variance of the three, as expected.

What we have found is that when the estimation method is least squares, deleting the irrelevant variable $X _ {2}$ can actually increase estimation variance, or equivalently, adding an irrelevant variable can decrease the estimation variance.

**Note (addendum).** Mathematical completion (self-contained realization and verification of (8.32)–(8.34)): To make the existence proof independent of `Exercise 8.17`, take the i.i.d. law from Section 7.4 with $\beta _ {1} = \beta _ {2} = 0$, $(X _ {1}, X _ {2}) \in \lbrace-1, +1\rbrace^{2}$ satisfying $ℙ(X _ {1} = X _ {2} = 1) = ℙ(X _ {1} = X _ {2} = -1) = 3/8$ and $ℙ(X _ {1} = 1, X _ {2} = -1) = ℙ(X _ {1} = -1, X _ {2} = 1) = 1/8$, and $e \mid (X _ {1}, X _ {2}) \sim \mathrm{N}(0, 5/4)$ on $\lbrace X _ {1} = X _ {2}\rbrace$ and $\mathrm{N}(0, 1/4)$ on $\lbrace X _ {1} \ne X _ {2}\rbrace$. Bounded regressors and conditional normality ensure `Assumption 7.2`, $𝔼[e \mid X] = 0$, and $\beta _ {2} = 0$, with $Q _ {11} = Q _ {22} = 1$, $Q _ {12} = \frac{6}{8} - \frac{2}{8} = \frac{1}{2}$ (so $Q _ {11 \cdot 2} = 1 - \frac{1}{4} = \frac{3}{4} \gt 0$ and $𝑸 _ {XX}^{-1} = \frac{4}{3}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr]$), $\Omega _ {11} = \Omega _ {22} = \frac{6}{8}\cdot\frac{5}{4} + \frac{2}{8}\cdot\frac{1}{4} = 1$, and $\Omega _ {12} = \frac{6}{8}\cdot\frac{5}{4} - \frac{2}{8}\cdot\frac{1}{4} = \frac{7}{8}$ ($\det\Omega = \frac{15}{64} \gt 0$). Evaluating the sandwich matrix gives $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = \frac{16}{9}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr]\bigl[\substack{1\cr 7/8}\mkern4mu \substack{7/8\cr 1}\bigr]\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr] = \frac{16}{9}\bigl[\substack{6/16\cr 3/32}\mkern4mu \substack{3/32\cr 6/16}\bigr] = \bigl[\substack{2/3\cr 1/6}\mkern4mu \substack{1/6\cr 2/3}\bigr]$, confirming $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = V _ {11} = \frac{2}{3}$ in (8.32), $\mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = Q _ {11}^{-2}\Omega _ {11} = 1$ in (8.33), and $\mathop{\mathrm{avar}}\nolimits[\bar{\beta} _ {1}] = V _ {11} - V _ {12}^{2}/V _ {22} = \frac{2}{3} - \frac{(1/6)^{2}}{2/3} = \frac{5}{8}$ in (8.34), so $\frac{5}{8} \lt \frac{2}{3} \lt 1$. Geometrically, long OLS estimates $\beta _ {1}$ using the residualized regressor $\widetilde{X} _ {1} = X _ {1} - \frac{1}{2}X _ {2}$, which assigns smaller weight ($\vert\widetilde{X} _ {1}\vert = \frac{1}{2}$) to high-variance states $\lbrace X _ {1} = X _ {2}\rbrace$ ($\sigma^{2}(X) = \frac{5}{4}$) and larger weight ($\vert\widetilde{X} _ {1}\vert = \frac{3}{2}$) to low-variance states $\lbrace X _ {1} \ne X _ {2}\rbrace$ ($\sigma^{2}(X) = \frac{1}{4}$).

**Note.** Section 8.9 gives the moments and the three numerical variances and draws the comparison. It assigns verification of the three numbers to Exercise 8.17 (UNVERIFIED). Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 581-581; proof lines 583-605; manuscript p. 207.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1566-L1647)
