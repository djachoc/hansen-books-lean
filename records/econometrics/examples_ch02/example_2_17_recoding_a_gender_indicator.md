[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.17 recoding a gender indicator)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
Consider the simple case of a single binary regressor. In this case the conditional expectation can only take two distinct values. For example,

$$
    𝔼[Y \mid \mathit{gender}]=\left\lbrace\begin{array}{ccc}
    \mu _ {0} & \text { if } & \mathit{gender}=\mathit{man} \cr
    \mu _ {1} & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right.
$$

To facilitate a mathematical treatment we record dummy variables with the values ${\lbrace0,1\rbrace}$. For example

$$
    X _ {1}=\left\lbrace\begin{array}{ccc}
    0 & \text { if } & \mathit{gender}=\mathit{man} \cr
    1 & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right. \qquad (2.15)
$$

Given this notation we write the conditional expectation as a linear function of the dummy variable $X _ {1}$. Thus $𝔼\left[Y \mid X _ {1}\right]=\beta _ {1} X _ {1}+\beta _ {2}$ where $\beta _ {1}=\mu _ {1}-\mu _ {0}$ and $\beta _ {2}=\mu _ {0}$. In this simple regression equation the intercept $\beta _ {2}$ is equal to the conditional expectation of $Y$ for the $X _ {1}=0$ subpopulation (men) and the slope $\beta _ {1}$ is equal to the difference in the conditional expectations between the two subpopulations.

Alternatively, we could have defined $X _ {1}$ as

$$
    X _ {1}=\left\lbrace\begin{array}{ccc}
    1 & \text { if } & \mathit{gender}=\mathit{man} \cr
    0 & \text { if } & \mathit{gender}=\mathit{woman} .
    \end{array}\right. \qquad (2.16)
$$

In this case, the regression intercept is the expectation for women (rather than for men) and the regression slope has switched signs. The two regressions are equivalent but the interpretation of the coefficients has changed. Therefore it is always important to understand the precise definitions of the variables, and illuminating labels are helpful. For example, labelling $X _ {1}$ as "gender" does not help distinguish between definitions (2.15) and (2.16). Instead, it is better to label $X _ {1}$ as "women" or "female" if definition (2.15) is used, or as "men" or "male" if (2.16) is used.

**Note (addendum).** Mathematical completion: Writing $X _ {1} = \mathbb{1}\lbrace\mathit{gender} = \mathit{woman}\rbrace$ in (2.15) and $\tilde{X} _ {1} = 1 - X _ {1} = \mathbb{1}\lbrace\mathit{gender} = \mathit{man}\rbrace$ in (2.16), the augmented regressor vectors are related by the nonsingular involutory transformation $\binom{\tilde{X} _ {1}}{1} = \bigl[\substack{-1\cr 0}\mkern4mu \substack{1\cr 1}\bigr]\binom{X _ {1}}{1}$, transforming $(\beta _ {1}, \beta _ {2})^{\prime} = (\mu _ {1} - \mu _ {0}, \mu _ {0})^{\prime}$ into $(\tilde{\beta} _ {1}, \tilde{\beta} _ {2})^{\prime} = \bigl[\substack{-1\cr 1}\mkern4mu \substack{0\cr 1}\bigr] (\beta _ {1}, \beta _ {2})^{\prime} = (\mu _ {0} - \mu _ {1}, \mu _ {1})^{\prime}$; both design matrices have determinant $\det 𝔼[XX^{\prime}] = \mathop{\mathrm{var}}\nolimits[X _ {1}] = p(1 - p)$ ($p := ℙ[X _ {1} = 1]$) and satisfy `Assumption 2.1` part 3 if and only if $0 \lt p \lt 1$ (and $𝔼\vert Y\vert \lt \infty$ defines $\mu _ {0}, \mu _ {1}$).

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 801-830; manuscript p. 31-32.
