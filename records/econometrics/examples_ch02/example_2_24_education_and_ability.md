[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.24 education and ability)

**Depends on:** Result (2.24 omitted variable bias)

**Statement.**
For example, suppose $Y$ is log wages, $X _ {1}$ is education, and $X _ {2}$ is intellectual ability. It seems reasonable to suppose that education and intellectual ability are positively correlated (highly able individuals attain higher levels of education) which means $\Gamma _ {12}\gt0$. It also seems reasonable to suppose that conditional on education, individuals with higher intelligence will earn higher wages on average, so that $\beta _ {2}\gt0$. This implies that $\Gamma _ {12} \beta _ {2}\gt0$ and $\gamma _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2}\gt\beta _ {1}$. Therefore, it seems reasonable to expect that in a regression of wages on education with intelligence omitted (as the latter is not measured), the coefficient on education is higher than in a regression where intelligence is included. In other words, in this context the omitted variable biases the regression coefficient upwards. It is possible, for example, that $\beta _ {1}=0$ so that education has no direct effect on wages yet $\gamma _ {1}=\Gamma _ {12} \beta _ {2}\gt0$ meaning that the regression coefficient on education alone is positive, but is a consequence of the unmodeled correlation between education and intellectual ability.

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1451-1451; manuscript p. 43.
