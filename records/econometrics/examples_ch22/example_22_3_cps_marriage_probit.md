[Econometrics: records](../README.md) / [`examples_ch22`](README.md)

### Example (22.3 CPS marriage probit)

**Depends on:** Definition (22.1 m-estimator and criterion function), Example (Section 22.2 Examples)

**Statement.**
We illustrate using the probit model of the previous section. We use the CPS dataset for $Y$ equal to an indicator that the individual is married ${ }^{1}$, and set the regressors equal to years of education, age, and age squared. We obtain the following estimates

$$
    ℙ[\mathit{married}=1]=\Phi\left(\underset{(.002)}{0.031}\nobreakspace\mathit{education}+\underset{(0.3)}{16.4}\left(\frac{\mathit{age}}{100}\right)-\underset{(0.4)}{16.7}\left(\frac{\mathit{age}}{100}\right)^{2}+\underset{(0.07)}{3.73}\right) .
$$

Standard error calculation will be discussed in Section 22.8. In this application we see that the probability of marriage is increasing in years of *education* and is an increasing yet concave function of *age*.

${ }^{1}$ We define *married*=1 if *marital* equals 1, 2, or 3.

**Note (addendum).** Mathematical completion: Writing $a = \mathit{age}/100$, the estimated probit index $u(\mathit{education}, a) = 0.031\thinspace\mathit{education} + 16.4a - 16.7a^{2} + 3.73$ has partial derivatives $\partial u / \partial\thinspace\mathit{education} = 0.031 \gt 0$ (so $\Phi(u)$ is strictly increasing in *education* since $\Phi' = \phi \gt 0$), $\partial u / \partial a = 16.4 - 33.4a$, and $\partial^{2}u / \partial a^{2} = -33.4 \lt 0$. However, the text's qualitative gloss that the probability of marriage is "an increasing yet concave function of *age*" requires two qualifications: (1) $\partial\Phi(u)/\partial a = \phi(u)(16.4 - 33.4a) \gt 0$ holds only up to the turning point $a^{\ast} = 16.4/33.4 \approx 0.4910$, i.e. $\mathit{age} \lt 49.10$ years, and is strictly *decreasing* for $\mathit{age} \gt 49.10$ years; and (2) for the nonlinear link $\Phi$, $\partial^{2}\Phi(u)/\partial a^{2} = \phi(u)[u _ {aa} - u(u _ {a})^{2}]$ is negative whenever $u \ge 0$ and $u _ {aa} \lt 0$, but can turn positive (convex) when $u \lt u _ {aa}/(u _ {a})^{2} \lt 0$ in the left tail (note also that the printed intercept $+3.73$ makes $u \gt 3.73$ and $\Phi(u) \gt 0.9999$ across ages ${0}\text{–}{98}$, indicating a likely sign slip for $-3.73$ in the reported table).

**Note.** Empirical binary probit illustration on CPS data; calculation of the reported standard errors is covered in Section 22.8. Section 22.3 Identification and Estimation. Source passage: Ch_22/Ch_22.md, lines 70-76, 426-426; manuscript p. 762.
