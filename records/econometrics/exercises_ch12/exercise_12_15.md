[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.15

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.12 two-stage least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.15** Take the linear instrumental variables equation $Y _ {1}=Z \beta _ {1}+Y _ {2} \beta _ {2}+e$ with $𝔼[e \mid Z]=0$ where both $X$ and $Z$ are scalar ${1 \times 1}$.

(a) Can the coefficients $\left(\beta _ {1}, \beta _ {2}\right)$ be estimated by 2SLS using $Z$ as an instrument for $Y _ {2}$ ?
Why or why not?
(b) Can the coefficients $\left(\beta _ {1}, \beta _ {2}\right)$ be estimated by 2SLS using $Z$ and $Z^{2}$ as instruments?
(c) For the 2SLS estimator suggested in (b), what is the implicit exclusion restriction?
(d) In (b) what is the implicit assumption about instrument relevance?
[Hint: Write down the implied reduced form equation for $Y _ {2}$.]
(e) In a generic application would you be comfortable with the assumptions in (c) and (d)?

**Note (printed slip).** The opening sentence prints 'where both $X$ and $Z$ are scalar ${1 \times 1}$' for the equation $Y _ 1 = Z\beta _ 1 + Y _ 2\beta _ 2 + e$; read 'where both $Y _ 2$ and $Z$ are scalar ${1 \times 1}$'.

**Note (addendum).** Mathematical completion (problem hypotheses): With the printed-slip correction ($Y _ {2}$ and $Z$ scalar in the no-intercept model $Y _ {1} = Z\beta _ {1} + Y _ {2}\beta _ {2} + e$), assume an i.i.d. sample $(Y _ {1i}, Y _ {2i}, Z _ {i}) _ {i=1}^{n}$ ($n \ge 2$) with $𝔼[Y _ {1}^{2}] \lt \infty$, $𝔼[Y _ {2}^{2}] \lt \infty$, $𝔼[Z^{4}] \lt \infty$, and for parts (b)–(d) assume the distribution of $Z$ is not supported solely on $\lbrace0, c\rbrace$ for any single constant $c \in ℝ$ so $𝔼[(Z, Z^{2})^{\prime}(Z, Z^{2})] \gt 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3575-3583; manuscript p. 409-410.
