[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.6 modified Fan-Gijbels ROT bandwidth)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.4 local linear sharp RDD estimator), Definition 19.2

**Statement.**
Our first suggestion is the Rule-of-Thumb (ROT) bandwidth (19.9) of Fan and Gijbels (1996) modified to allow for a discontinuity at $x=c$. The method requires a reference model. A modest extension of Fan-Gijbels' approach is a $q^{t h}$ order polynomial plus a level shift discontinuity. This model is

$$
    m(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {q} x^{q}+\beta _ {q+1} D
$$

where $D=\mathbb{1}\lbrace x \geq c\rbrace$. Estimate this model by least squares, obtain coefficient estimates and the variance estimate $\widehat{\sigma}^{2}$. From the coefficient estimates calculate the estimated second derivative

$$
    \widehat{m}^{\prime \prime}(x)=2 \widehat{\beta} _ {2}+6 \widehat{\beta} _ {3} x+12 \widehat{\beta} _ {4} x^{2}+\cdots+q(q-1) \widehat{\beta} _ {q} x^{q-2} .
$$

The constant $\bar{B}$ in (19.9) is estimated by

$$
    \widehat{B}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{1}{2} \widehat{m}^{\prime \prime}\left(X _ {i}\right)\right)^{2} \mathbb{1}\left\lbrace\xi _ {1} \leq X _ {i} \leq \xi _ {2}\right\rbrace
$$

where $\left[\xi _ {1}, \xi _ {2}\right]$ is the region of evaluation (and can be set to equal to the support of $X$ when the latter is bounded). The reference bandwidth (19.9) is then

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{\widehat{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (21.3)
$$

Fan-Gijbels recommend $q=4$ but other choices can be used for the polynomial order. The ROT bandwidth (21.3) is appropriate for any normalized (variance one) kernel. For the unnormalized rectangular kernel $K(u)=1 / 2$ for $\vert u\vert \leq 1$ replace the constant 0.58 with 1.00. For the unnormalized Triangular kernel $K(u)=1-\vert u\vert$ for $\vert u\vert \leq 1$ replace the constant 0.58 with 1.42.

**Referenced equations:**

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{n \widehat{B}}\right)^{1 / 5} . \qquad (19.9)
$$

**Note (addendum).** Mathematical completion: Algebraic well-posedness of (21.3) requires polynomial order $q \ge 2$ (for $q \in \lbrace0, 1\rbrace$, $\widehat{m}^{\prime\prime}(x) \equiv 0$ forces $\widehat{B} = 0$ and $h _ {\mathrm{rot}} = +\infty$), full column rank $q + 2$ of the global OLS design matrix $[1, X _ {i}, \dots, X _ {i}^{q}, D _ {i}]$ (requiring observations on both sides of $c$ and at least $q + 1$ distinct $X _ {i}$ values), $\xi _ {2} \gt \xi _ {1}$, $\widehat{\sigma}^{2} \gt 0$, and $\widehat{B} \gt 0$. Two approximations underlie (21.3): first, the pilot polynomial $m(x) = \sum _ {j=0}^{q}\beta _ {j}x^{j} + \beta _ {q+1}D$ constrains $m^{(r)}(c+) = m^{(r)}(c-)$ for all $r \ge 1$, whereas interacting $(x - c)^{j}$ with $D$ is needed to capture curvature jumps $m^{\prime\prime}(c+) \ne m^{\prime\prime}(c-)$; second, (21.3) targets interior global AIMSE (`Theorem 19.3`, `Definition (19.9 Rule-of-Thumb bandwidth)`), where for an arbitrary second-order kernel $K _ {0}$ with $\mu _ {2}(K _ {0}) = \int u^{2}K _ {0}(u)\thinspace du = \sigma _ {0}^{2}$ and roughness $R _ {K _ {0}} = \int K _ {0}(u)^{2}\thinspace du$, the prefactor is $(R _ {K _ {0}}/(4\mu _ {2}(K _ {0})^{2}))^{1/5} = \sigma _ {0}^{-1}(R _ {K}/4)^{1/5}$ (`hansen_2022_probabilitystatistics :: Definition 17.2`): rescaling ${0.58}$ by $\sigma _ {0}^{-1} = \sqrt{3}$ for $K _ {0}(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$ gives $0.58\sqrt{3} \approx 1.0046$ (exact $(9/8)^{1/5} \approx 1.0238$), and rescaling by $\sigma _ {0}^{-1} = \sqrt{6}$ for $K _ {0}(u) = (1 - \vert u\vert)\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$ gives $0.58\sqrt{6} \approx 1.4207$ (exact $6^{1/5} \approx 1.4310$), whereas minimizing boundary AMSE of $\widehat{\theta}$ directly at $x = c$ replaces $(R _ {K}, 1)$ by $(R _ {K}^{\ast}, \vert\sigma _ {K^{\ast}}^{2}\vert)$ and requires regularizing $\vert m^{\prime\prime}(c+) - m^{\prime\prime}(c-)\vert$ (Imbens and Kalyanaraman (2012, Proposition 1)).

**Note.** Section 21.6 Bandwidth Selection. Source passage: Ch_21/Ch_21.md, lines 159-183; manuscript p. 751-752.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Imbens, Guido W., and Karthik Kalyanaraman (2012): “Optimal bandwidth choice for the regression discontinuity estimator,” *Review of Economic Studies*, 79, 933-959. · [DOI 10.1093/restud/rdr043](https://doi.org/10.1093/restud/rdr043)
