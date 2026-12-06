[Econometrics: records](../README.md) / [`examples_ch23`](README.md)

### Example (23.5 Box-Cox linearized regressor)

**Depends on:** Definition (23.1 Box-Cox regression model), Definition (23.5 estimated linearized regressor)

**Statement.**
Take, for example, the Box-Cox regression model for which $m\left(x, \beta _ {0}, \beta _ {1}, \lambda\right)=\beta _ {0}+\beta _ {1} x^{(\lambda)}$. We calculate that for ${\lambda \neq 0}$

$$
    m _ {\theta}\left(x, \beta _ {0}, \beta _ {1}, \lambda\right)=\left(\begin{array}{c}
    \frac{\partial}{\partial \beta _ {0}}\left(\beta _ {0}+\beta _ {1} x^{(\lambda)}\right) \cr
    \frac{\partial}{\partial \beta _ {1}}\left(\beta _ {0}+\beta _ {1} x^{(\lambda)}\right) \cr
    \frac{\partial}{\partial \beta _ {\lambda}}\left(\beta _ {0}+\beta _ {1} x _ {i}^{(\lambda)}\right)
    \end{array}\right)=\left(\begin{array}{c}
    1 \cr
    x^{(\lambda)} \cr
    \frac{x^{\lambda} \log (x)-x^{(\lambda)}}{\lambda}
    \end{array}\right) .
$$

For $\lambda=0$ the third entry is $\log ^{2}(x) / 2$. The estimate is obtained by replacing $\lambda$ with the estimator $\widehat{\lambda}$. Hence for $\widehat{\lambda} \neq 0$

$$
    \widehat{m} _ {\theta i}=\left(\begin{array}{c}
    1 \cr
    x^{(\widehat{\lambda})} \cr
    \frac{1-x^{\widehat{\lambda}}+\lambda x^{\widehat{\lambda}} \log (x)}{\widehat{\lambda}^{2}}
    \end{array}\right) .
$$

**Note (printed slip).** In the display for $m _ {\theta}(x, \beta _ {0}, \beta _ {1}, \lambda)$, the third component prints $\frac{\partial}{\partial \beta _ {\lambda}}(\beta _ {0}+\beta _ {1} x _ {i}^{(\lambda)}) = \frac{x^{\lambda} \log(x)-x^{(\lambda)}}{\lambda}$ and the text below gives $\log^{2}(x)/2$ at $\lambda=0$; read $\frac{\partial}{\partial \lambda}(\beta _ {0}+\beta _ {1} x^{(\lambda)}) = \beta _ {1}\frac{x^{\lambda} \log(x)-x^{(\lambda)}}{\lambda}$ for ${\lambda \neq 0}$ and $\beta _ {1}\log^{2}(x)/2$ for $\lambda = 0$.

**Note (printed slip).** In the display for $\widehat{m} _ {\theta i}$, the right-hand side prints $x^{(\widehat{\lambda})}$ and $\frac{1-x^{\widehat{\lambda}}+\lambda x^{\widehat{\lambda}} \log(x)}{\widehat{\lambda}^{2}}$; read $X _ {i}$ in place of $x$, $\widehat{\lambda}$ in place of the unhatted $\lambda$ in the numerator, and multiply the third entry by $\widehat{\beta} _ {1}$.

**Note (addendum).** Mathematical completion: Supplying the omitted calculus steps (with the missing $\beta _ {1}$ and $\widehat{\beta} _ {1}$ factors and $\widehat{\lambda}$ typo restored per the printed-slip notes), for $x \gt 0$ and ${\lambda \ne 0}$, differentiating $x^{(\lambda)} = \lambda^{-1}(e^{\lambda\log x} - 1)$ by the quotient rule gives $\frac{\partial}{\partial\lambda}x^{(\lambda)} = \frac{\lambda x^{\lambda}\log x - (x^{\lambda} - 1)}{\lambda^{2}} = \frac{x^{\lambda}\log x - x^{(\lambda)}}{\lambda} = \frac{1 - x^{\lambda} + \lambda x^{\lambda}\log x}{\lambda^{2}}$, confirming that the two rational expressions in the first and second displays are algebraically identical at $(x, \lambda) = (X _ {i}, \widehat{\lambda})$. Furthermore, substituting $e^{u} = \sum _ {m=0}^{\infty}\frac{u^{m}}{m!}$ with $u = \lambda\log x$ into $\frac{1 - e^{u} + ue^{u}}{u^{2}} = \sum _ {m=2}^{\infty}\frac{m - 1}{m!}u^{m-2}$ yields $\frac{\partial}{\partial\lambda}x^{(\lambda)} = (\log x)^{2}\sum _ {m=2}^{\infty}\frac{m - 1}{m!}(\lambda\log x)^{m-2}$ for all $\lambda \in ℝ$, proving both $\frac{\partial}{\partial\lambda}x^{(\lambda)}\big\vert _ {\lambda=0} = \frac{1}{2}(\log x)^{2}$ and $C^{\infty}$ continuity across $\lambda = 0$ (and providing a cancellation-free formula when $\vert\widehat{\lambda}\log X _ {i}\vert$ is near machine root-precision, where $1 - X _ {i}^{\widehat{\lambda}} + \widehat{\lambda}X _ {i}^{\widehat{\lambda}}\log X _ {i}$ suffers $O(u/\widehat{\lambda}^{2})$ subtractive roundoff).

**Note.** Section 23.5 Covariance Matrix Estimation. Source passage: Ch_23/Ch_23.md, lines 201-223; manuscript p. 778.
