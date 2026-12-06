[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.10 ratio of coefficients)

**Depends on:** Theorem 7.9

**Statement.**
To illustrate the case of a nonlinear transformation take the example $\theta=\beta _ {j} / \beta _ {l}$ for $j \neq l$. Then

$$
    𝑹=\frac{\partial}{\partial \beta} r(\beta)=\left(\begin{array}{c}
    \frac{\partial}{\partial \beta _ {1}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {j}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {\ell}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {k}}\left(\beta _ {j} / \beta _ {l}\right)
    \end{array}\right)=\left(\begin{array}{c}
    0 \cr
    \vdots \cr
    1 / \beta _ {l} \cr
    \vdots \cr
    -\beta _ {j} / \beta _ {l}^{2} \cr
    \vdots \cr
    0
    \end{array}\right) \qquad (7.26)
$$

so

$$
    𝑽 _ {\theta}=𝑽 _ {j j} / \beta _ {l}^{2}+𝑽 _ {l l} \beta _ {j}^{2} / \beta _ {l}^{4}-2 𝑽 _ {j l} \beta _ {j} / \beta _ {l}^{3}
$$

where $𝑽 _ {a b}$ denotes the $a b^{t h}$ element of $𝑽 _ {\beta}$.

**Note (addendum).** Mathematical completion: Requires $k \ge 2$ and the omitted identification/regularity condition $\beta _ {l} \ne 0$ (note lines 137 and 689 print $\beta _ {\ell}$ once in the middle of $\beta _ {l}$). On the open domain $U = \lbrace b \in ℝ^{k} : b _ {l} \ne 0\rbrace \ni \beta$, $r(b) = b _ {j}/b _ {l}$ is $C^{\infty}$ with gradient $𝑹 = \beta _ {l}^{-1}e _ {j} - \beta _ {j}\beta _ {l}^{-2}e _ {l}$ satisfying $\Vert 𝑹\Vert^{2} = \beta _ {l}^{-2} + \beta _ {j}^{2}\beta _ {l}^{-4} \ge \beta _ {l}^{-2} \gt 0$ (`Assumption 7.3` holds with $q = 1$), and expanding $𝑹'𝑽 _ {\beta}𝑹$ using symmetry $𝑽 _ {l j} = 𝑽 _ {j l}$ gives the displayed variance. If $\beta _ {l} = 0$ (violating `Assumption 7.3`), $\widehat{\beta} _ {j}/\widehat{\beta} _ {l}$ diverges in probability when $\beta _ {j} \ne 0$ and converges in distribution to a non-Gaussian Cauchy-type ratio of correlated normals $(\sqrt{n}\widehat{\beta} _ {j})/(\sqrt{n}\widehat{\beta} _ {l})$ when $\beta _ {j} = 0$ (Fieller (1954)).

**Note.** Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 681-709; manuscript p. 176.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)
