[Econometrics: records](../README.md) / [`examples_ch08`](README.md)

### Example (8.9 heteroskedastic exclusion restriction)

**Depends on:** Result (8.9 exclusion restriction variances), Exercise 8.17

**Statement.**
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

**Note (addendum).** Mathematical completion: Checking the moment arithmetic explicitly (and noting a numerical slip in the corresponding Section 7.4 display of Chapter 7, which printed prefactor $\frac{9}{16}$ in place of $(\frac{4}{3})^{2} = \frac{16}{9}$ and $\frac{4}{3}$ in place of $\frac{16}{9}\cdot\frac{3}{8} = \frac{2}{3}$): from $Q _ {11} = Q _ {22} = 1$ and $Q _ {12} = \frac{1}{2}$, we get $Q _ {11 \cdot 2} = 1 - (\frac{1}{2})^{2} = \frac{3}{4}$ and $𝑸 _ {XX}^{-1} = \frac{4}{3}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr]$; combining with $\Omega = \bigl[\substack{1\cr 7/8}\mkern4mu \substack{7/8\cr 1}\bigr]$ gives $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = \bigl[\substack{2/3\cr 1/6}\mkern4mu \substack{1/6\cr 2/3}\bigr]$. Hence $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = V _ {11} = \frac{2}{3}$ in (8.32), $\mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = Q _ {11}^{-2}\Omega _ {11} = 1$ in (8.33), and $\bar{\beta} _ {1} = \widehat{\beta} _ {1} - \widehat{V} _ {12}\widehat{V} _ {22}^{-1}\widehat{\beta} _ {2} = \widehat{\beta} _ {1} - (\frac{1}{4} + o _ {p}(1))\widehat{\beta} _ {2}$ yields $\mathop{\mathrm{avar}}\nolimits[\bar{\beta} _ {1}] = V _ {11} - V _ {12}^{2}/V _ {22} = \frac{2}{3} - \frac{1/36}{2/3} = \frac{5}{8}$ in (8.34). More generally, for standardized scalar regressors ($Q _ {11} = Q _ {22} = 1$, $Q _ {12} = \rho \in (-1, 1) \setminus \lbrace0\rbrace$) with $\Omega _ {11} = \Omega _ {22} = 1$ and $\vert\Omega _ {12}\vert \le 1$, $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = (1 - \rho^{2})^{-2}(1 - 2\rho\Omega _ {12} + \rho^{2}) \lt 1 = \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}]$ occurs whenever $2\rho\Omega _ {12} \gt \rho^{2}(3 - \rho^{2})$ (at $\rho = \frac{1}{2}$, whenever $\Omega _ {12} \gt \frac{11}{16}$, satisfied here by $\Omega _ {12} = \frac{7}{8} = \frac{14}{16}$).

**Note.** Section 8.9 works the numerical example from Section 7.4 and refers the arithmetic to Exercise 8.17 (UNVERIFIED). This passage also supplies the argument for the variance reversal result. Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 583-605; manuscript p. 207.
