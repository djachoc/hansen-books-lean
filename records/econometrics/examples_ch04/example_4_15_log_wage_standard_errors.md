[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.15 log wage standard errors)

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Result (4.15 coefficient standard errors), Example (Section 3.7 Illustration)

**Statement.**
To illustrate, we return to the log wage regression (3.12) of Section 3.7. We calculate that $s^{2}=0.160$. Therefore the homoskedastic covariance matrix estimate is

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1} 0.160=\left(\begin{array}{cc}
    0.002 & -0.031 \cr
    -0.031 & 0.499
    \end{array}\right) .
$$

We also calculate that

$$
    \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2}=\left(\begin{array}{ll}
    763.26 & 48.513 \cr
    48.513 & 3.1078
    \end{array}\right) .
$$

Therefore the HC2 covariance matrix estimate is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} & =\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1}\left(\begin{array}{ll}
    763.26 & 48.513 \cr
    48.513 & 3.1078
    \end{array}\right)\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1} \cr
    & =\left(\begin{array}{cc}
    0.001 & -0.015 \cr
    -0.015 & 0.243
    \end{array}\right) . \qquad (4.43)
    \end{aligned}
$$

The standard errors are the square roots of the diagonal elements of these matrices. A conventional format to write the estimated equation with standard errors is

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.031)}{0.155} \mathit{education}+\underset{(0.493)}{0.698} . \qquad (4.44)
$$

Alternatively, standard errors could be calculated using the other formulae. We report the different standard errors in the following table.

Table 4.1: Standard Errors

| &nbsp; | Education | Intercept |
| :--- | :--- | :--- |
| Homoskedastic (4.35) | 0.045 | 0.707 |
| HC0 (4.36) | 0.029 | 0.461 |
| HC1 (4.37) | 0.030 | 0.486 |
| HC2 (4.38) | 0.031 | 0.493 |
| HC3 (4.39) | 0.033 | 0.527 |

The homoskedastic standard errors are noticeably different (larger in this case) than the others. The robust standard errors are reasonably close to one another though the HC3 standard errors are larger than the others.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.155 \textit{education}+0.698 . \qquad (3.12)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} . \qquad (4.35)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.36)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.37)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \bar{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.38)
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Checking the exact ${2 \times 2}$ matrix arithmetic for the $n = 20, k = 2$ subsample of Section 3.7: $\det(𝑿'𝑿) = 5010(20) - 314^{2} = 100{,}200 - 98{,}596 = 1604 \gt 0$, so $(𝑿'𝑿)^{-1} = \frac{1}{1604}\bigl[\substack{20\cr -314}\mkern4mu \substack{-314\cr 5010}\bigr]$. Multiplying by $s^{2} = 0.160$ yields exact entries $\widehat{𝑽} _ {\widehat{\beta}}^{0} = \bigl[\substack{0.001995\cr -0.031322}\mkern4mu \substack{-0.031322\cr 0.499751}\bigr]$ (note ${0.499751}$ is truncated rather than rounded to ${0.499}$ in the display, while its square root $\sqrt{0.499751} = 0.70693 \approx 0.707$ and $\sqrt{0.001995} = 0.04467 \approx 0.045$ match Table 4.1). Similarly, sandwiching $\bigl[\substack{763.26\cr 48.513}\mkern4mu \substack{48.513\cr 3.1078}\bigr]$ by $(𝑿'𝑿)^{-1}$ gives $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} = \frac{1}{1604^{2}}\bigl[\substack{2397.3688\cr -38086.944}\mkern4mu \substack{-38086.944\cr 624992.1}\bigr] = \bigl[\substack{0.0009318\cr -0.014804}\mkern4mu \substack{-0.014804\cr 0.242921}\bigr]$, with square roots $\sqrt{0.0009318} = 0.03053 \approx 0.031$ and $\sqrt{0.242921} = 0.49287 \approx 0.493$ matching (4.44) and Table 4.1, and $\mathrm{HC1} = \sqrt{20/18}\thinspace\mathrm{HC0} = 1.05409\thinspace\mathrm{HC0}$ matching $(0.029, 0.461) \mapsto (0.030, 0.486)$.

**Note.** Section 4.15 Standard Errors. Source passage: Ch_04/Ch_04.md, lines 989-1049; manuscript p. 117.
