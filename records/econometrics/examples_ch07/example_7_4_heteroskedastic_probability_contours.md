[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.4 heteroskedastic probability contours)

**Depends on:** Definition (7.3 asymptotic covariance matrix and sandwich form), Example (7.4 homoskedastic probability contours)

**Statement.**
This finding that the correlation of the regressors is of opposite sign of the correlation of the coefficient estimates is sensitive to the assumption of homoskedasticity. If the errors are heteroskedastic then this relationship is not guaranteed.

This can be seen through a simple constructed example. Suppose that $X _ {1}$ and $X _ {2}$ only take the values $\lbrace-1, +1\rbrace$, symmetrically, with $ℙ\left[X _ {1}=X _ {2}=1\right]=ℙ\left[X _ {1}=X _ {2}=-1\right]=3 / 8$, and $ℙ\left[X _ {1}=1, X _ {2}=-1\right]=$ $ℙ\left[X _ {1}=-1, X _ {2}=1\right]=1 / 8$. You can check that the regressors are mean zero, unit variance and correlation 0.5, which is identical with the setting displayed in Figure 7.3(a).

Now suppose that the error is heteroskedastic. Specifically, suppose that $𝔼\left[e^{2} \mid X _ {1}=X _ {2}\right]=5 / 4$ and $𝔼\left[e^{2} \mid X _ {1} \neq X _ {2}\right]=1 / 4$. You can check that $𝔼\left[e^{2}\right]=1, 𝔼\left[X _ {1}^{2} e^{2}\right]=𝔼\left[X _ {2}^{2} e^{2}\right]=1$ and $𝔼\left[X _ {1} X _ {2} e _ {i}^{2}\right]=7 / 8$.
Therefore

$$
    \begin{aligned}
    𝑽 _ {\beta} & =𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} \cr
    & =\frac{9}{16}\left[\begin{array}{cc}
    1 & -\frac{1}{2} \cr
    -\frac{1}{2} & 1
    \end{array}\right]\left[\begin{array}{ll}
    1 & \frac{7}{8} \cr
    \frac{7}{8} & 1
    \end{array}\right]\left[\begin{array}{cc}
    1 & -\frac{1}{2} \cr
    -\frac{1}{2} & 1
    \end{array}\right] \cr
    & =\frac{4}{3}\left[\begin{array}{ll}
    1 & \frac{1}{4} \cr
    \frac{1}{4} & 1
    \end{array}\right] .
    \end{aligned}
$$

Thus the coefficient estimators $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are positively correlated (their correlation is 1/4.) The joint probability contours of their asymptotic distribution is displayed in Figure 7.3(b). We can see how the two estimators are positively associated.

What we found through this example is that in the presence of heteroskedasticity there is no simple relationship between the correlation of the regressors and the correlation of the parameter estimators.

*[Figure 7.3: image not reproduced; see manuscript p. 169.]*
(a) Homoskedastic Case     (b) Heteroskedastic Case

Figure 7.3: Contours of Joint Distribution of $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$

**Note (printed slip).** The last moment in the sentence is printed as E[X₁X₂eᵢ²] = 7/8, with a stray observation subscript i on the error. Read E[X₁X₂e²] = 7/8, a population moment like the others in the sentence. Exercise 7.4(f) prints it without the subscript.

**Note (printed slip).** The display prints V_β = (9/16) × (product of three matrices) = (4/3) × [1, 1/4; 1/4, 1]. Both scalars are wrong. Here Q_XX = [1, 1/2; 1/2, 1], so its inverse is (4/3) × [1, −1/2; −1/2, 1], and the factor in front of the three matrices is (4/3)² = 16/9, not 9/16. The product of the three printed matrices is (3/8) × [1, 1/4; 1/4, 1], so V_β = (2/3) × [1, 1/4; 1/4, 1], not (4/3) × [1, 1/4; 1/4, 1]. The correlation 1/4 between the two estimators is unaffected.

**Note (addendum).** Mathematical completion: A concrete probability space realizing all stated conditions under `Assumption 7.2` with valid orthogonality $𝔼[X e] = 0$ sets $(X _ {1}, X _ {2}) \in \lbrace-1, +1\rbrace^{2}$ with the given probabilities, $\beta = 0$, and $Y = e$ where $e \mid (X _ {1}, X _ {2}) \sim \mathrm{N}(0, 5/4)$ on $\lbrace X _ {1} = X _ {2}\rbrace$ (probability ${6}/8 = 3/4$) and $\mathrm{N}(0, 1/4)$ on $\lbrace X _ {1} \ne X _ {2}\rbrace$ (probability ${2}/8 = 1/4$), so bounded $(X _ {1}, X _ {2})$ and conditional normality guarantee finite moments of all orders and $𝔼[e \mid X _ {1}, X _ {2}] = 0$. In general, for unit-variance mean-zero regressors with correlation $\rho \in (-1, 1)$, expanding $𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}$ shows $[𝑽 _ {\beta}] _ {12} = (1 - \rho^{2})^{-2}[(1 + \rho^{2})\Omega _ {12} - \rho(\Omega _ {11} + \Omega _ {22})]$, so positive regressor correlation ${\rho \gt 0}$ coexists with positive estimator correlation $[𝑽 _ {\beta}] _ {12} \gt 0$ if and only if $(1 + \rho^{2})\Omega _ {12} \gt \rho(\Omega _ {11} + \Omega _ {22})$ (here $\frac{5}{4}\cdot\frac{7}{8} = \frac{35}{32} \gt 1 = \frac{1}{2}(1 + 1)$, tilting the major contour axis to $b _ {2} = b _ {1}$).

**Note.** Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 277-311; manuscript p. 168-169.
