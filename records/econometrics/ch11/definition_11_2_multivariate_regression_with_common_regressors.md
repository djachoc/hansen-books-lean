[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.2 multivariate regression with common regressors)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
In many applications the regressor vectors $X _ {j}$ are common across the variables $j$, so $X _ {j}=X$ and $k _ {j}=k$. By this we mean that the same variables enter each equation with no exclusion restrictions. Several important simplifications occur in this context. One is that we can write (11.2) using the notation

$$
    Y=𝑩^{\prime} X+e \qquad (11.3)
$$

where $𝑩=\left(\beta _ {1}, \beta _ {2}, \cdots, \beta _ {m}\right)$ is $k \times m$. Another is that we can write the joint system of observations in the $n \times m$ matrix notation $𝒀=𝑿 𝑩+𝑬$ where

$$
    𝒀=\left(\begin{array}{c}
    Y _ {1}^{\prime} \cr
    \vdots \cr
    Y _ {n}^{\prime}
    \end{array}\right), \quad 𝑬=\left(\begin{array}{c}
    e _ {1}^{\prime} \cr
    \vdots \cr
    e _ {n}^{\prime}
    \end{array}\right), \quad 𝑿=\left(\begin{array}{c}
    X _ {1}^{\prime} \cr
    \vdots \cr
    X _ {n}^{\prime}
    \end{array}\right) .
$$

Another convenient implication of common regressors is that we have the simplification

$$
    \bar{X}=\left(\begin{array}{cccc}
    X^{\prime} & 0 & \cdots & 0 \cr
    0 & X^{\prime} & & 0 \cr
    \vdots & \vdots & & \vdots \cr
    0 & 0 & \cdots & X^{\prime}
    \end{array}\right)=𝑰 _ {m} \otimes X^{\prime}
$$

where ⊗ is the Kronecker product (see Appendix A.21).

**Referenced equations:**

$$
    Y=\bar{X} \beta+e . \qquad (11.2)
$$

**Note (addendum).** Mathematical completion: Distinguish the $n \times m$ data matrix $𝒀 _ {\mathrm{mat}} := [Y _ {1}, \dots, Y _ {n}]^{\prime}$ introduced here from the $mn \times 1$ observation-stacked vector $𝒀 _ {\mathrm{vec}} := (Y _ {1}^{\prime}, \dots, Y _ {n}^{\prime})^{\prime}$ of `Definition (11.2 multivariate regression system)` (both printed as $𝒀$). Using $\beta = (\beta _ {1}^{\prime}, \dots, \beta _ {m}^{\prime})^{\prime} = \mathop{\mathrm{vec}}\nolimits(𝑩)$ where $𝑩 = [\beta _ {1}, \dots, \beta _ {m}] \in ℝ^{k \times m}$ and `Theorem A.7` part 9 ($\mathop{\mathrm{vec}}\nolimits(𝑨𝑩𝑪) = (𝑪^{\prime} \otimes 𝑨)\mathop{\mathrm{vec}}\nolimits(𝑩)$; Magnus and Neudecker (2019, Theorem 2.2)), each observation satisfies $\bar{X} _ {i}\beta = (𝑰 _ {m} \otimes X _ {i}^{\prime})\mathop{\mathrm{vec}}\nolimits(𝑩) = \mathop{\mathrm{vec}}\nolimits(X _ {i}^{\prime}𝑩𝑰 _ {m}) = 𝑩^{\prime}X _ {i}$, while vectorizing $𝒀 _ {\mathrm{mat}} = 𝑿𝑩 + 𝑬$ columnwise gives $\mathop{\mathrm{vec}}\nolimits(𝒀 _ {\mathrm{mat}}) = (𝑰 _ {m} \otimes 𝑿)\beta + \mathop{\mathrm{vec}}\nolimits(𝑬)$ and rowwise gives $𝒀 _ {\mathrm{vec}} = \mathop{\mathrm{vec}}\nolimits(𝒀 _ {\mathrm{mat}}^{\prime}) = (𝑿 \otimes 𝑰 _ {m})\mathop{\mathrm{vec}}\nolimits(𝑩^{\prime}) + \mathop{\mathrm{vec}}\nolimits(𝑬^{\prime}) = \overline{𝑿}\beta + 𝒆$ with $\overline{𝑿} = [(𝑰 _ {m} \otimes X _ {1}), \dots, (𝑰 _ {m} \otimes X _ {n})]^{\prime}$.

**Note.** Appendix A.21 defines the Kronecker product used in the stacked regressor identity. Cross-part links recorded by the extractor: Theorem A.7 (mentioned; a Definition does not depend on a result). Section 11.2 Regression Systems. Source passage: Ch_11/Ch_11.md, lines 73-108; manuscript p. 308.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
