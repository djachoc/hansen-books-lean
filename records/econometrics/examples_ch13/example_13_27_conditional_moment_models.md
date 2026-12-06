[Econometrics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.27 conditional moment models)

**Depends on:** Definition (13.27 conditional moment equation model)

**Statement.**
For example, the linear model $Y=X^{\prime} \beta+e$ with instruments $Z$ falls into this class under the assumption $𝔼[e \mid Z]=0$. In this case $e _ {i}(\beta)=Y _ {i}-X _ {i}^{\prime} \beta$.

It is also helpful to realize that conventional regression models also fall into this class except that in this case $X=Z$. For example, in linear regression $e _ {i}(\beta)=Y _ {i}-X _ {i}^{\prime} \beta$, while in a nonlinear regression model $e _ {i}(\beta)=Y _ {i}-m\left(X _ {i}, \beta\right)$. In a joint model of the conditional expectation $𝔼[Y \mid X=x]=x^{\prime} \beta$ and variance $\mathop{\mathrm{var}}\nolimits[Y \mid X=x]=f(x)^{\prime} \gamma$, then

$$
    e _ {i}(\beta, \gamma)=\left\lbrace\begin{array}{c}
    Y _ {i}-X _ {i}^{\prime} \beta \cr
    \left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}-f\left(X _ {i}\right)^{\prime} \gamma
    \end{array} .\right.
$$

Here $s=2$.

**Note (addendum).** Mathematical completion: In the joint conditional mean and variance system ($s = 2$), well-posedness of $𝔼[e _ {i}(\beta, \gamma) \mid X _ {i}] = 0$ $ℙ$-a.s. requires $𝔼[Y _ {i}^{2} \mid X _ {i}] \lt \infty$ a.s. (guaranteed when $𝔼[Y _ {i}^{2}] \lt \infty$) and Borel measurability of $f(X _ {i})$: at $(\beta _ {0}, \gamma _ {0})$, $𝔼[Y _ {i} - X _ {i}^{\prime}\beta _ {0} \mid X _ {i}] = 0$ a.s. means $𝔼[Y _ {i} \mid X _ {i}] = X _ {i}^{\prime}\beta _ {0}$ a.s., and substituting this into the second coordinate gives $𝔼[(Y _ {i} - X _ {i}^{\prime}\beta _ {0})^{2} - f(X _ {i})^{\prime}\gamma _ {0} \mid X _ {i}] = \mathop{\mathrm{var}}\nolimits[Y _ {i} \mid X _ {i}] - f(X _ {i})^{\prime}\gamma _ {0} = 0$ a.s., which additionally requires $f(X _ {i})^{\prime}\gamma _ {0} \ge 0$ a.s. (and $f(X _ {i})^{\prime}\gamma _ {0} \gt 0$ a.s. for nondegenerate optimal weighting in `Definition (13.27 optimal instrument in conditional moment models)`).

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 847-858; manuscript p. 434.
