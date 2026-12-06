[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.21 influential wage observation)

**Depends on:** Example (Section 3.7 Illustration), Definition (3.21 maximum prediction change), Definition (3.19 leverage value)

**Statement.**
For an empirical illustration consider the log wage regression (3.13) for single Asian men. This regression, which has 268 observations, has $\text{Influence}=0.29$. This means that the most influential observation, when deleted, changes the predicted (fitted) value of the dependent variable $\log$ (*wage*) by 0.29, or equivalently the average wage by 29\%. This is a meaningful change and suggests further investigation. We examine the influential observation, and find that its leverage $h _ {i i}$ is 0.33. It is a moderately large leverage value, meaning that the regressor $X _ {i}$ is somewhat unusual. Examining further, we find that this individual is 65 years old with 8 years education, so that his potential work experience is 51 years. This is the highest experience in the subsample – the next highest is 41 years. The large leverage is due to his unusual characteristics (very low education and very high experience) within this sample. Essentially, regression (3.13) is attempting to estimate the conditional mean at $\textit{experience}=51$ with only one observation. It is not surprising that this observation determines the fit and is thus influential. A reasonable conclusion is the regression function can only be estimated over a smaller range of *experience*. We restrict the sample to individuals with less than 45 years experience, re-estimate, and obtain the following estimates.

$$
    \widehat{\log (\textit{wage})}=0.144 \textit{education}+0.043 \textit{experience}-0.095 \textit{experience}^{2} / 100+0.531 . \qquad (3.49)
$$

For this regression, we calculate that $\text{Influence}=0.11$, which is greatly reduced relative to the regression (3.13). Comparing (3.49) with (3.13), the slope coefficient for education is essentially unchanged, but the coefficients on experience and its square have slightly increased.

By eliminating the influential observation equation (3.49) can be viewed as a more robust estimate of the conditional mean for most levels of *experience*. Whether to report (3.13) or (3.49) in an application is largely a matter of judgment.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

**Note (addendum).** Mathematical completion: A shift of $\vert\widehat{Y} _ {i} - \widetilde{Y} _ {i}\vert = 0.29$ in fitted $\log(\textit{wage})$ corresponds to a first-order log-point approximation of $29{\char"25}$ (exact multiplicative factor $\exp(0.29) - 1 \approx +33.6{\char"25}$ or $\exp(-0.29) - 1 \approx -25.2{\char"25}$ on $\exp(\widehat{Y} _ {i}){}$), and combining $\vert h _ {ii}\widetilde{e} _ {i}\vert = 0.29$ with $h _ {i i} = 0.33$ at the $\textit{experience} = 51$ observation implies a leave-one-out prediction error magnitude $\vert\widetilde{e} _ {i}\vert \approx 0.29/0.33 \approx 0.88$ and full-sample residual magnitude $\vert\widehat{e} _ {i}\vert = (1 - h _ {ii})\vert\widetilde{e} _ {i}\vert \approx 0.59$ (`Theorem 3.7`).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1214-1222; manuscript p. 86.
