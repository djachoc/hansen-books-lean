[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.20 vector derivative)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
Let $𝒙=\left(x _ {1}, \ldots, x _ {k}\right)^{\prime}$ be $k \times 1$ and $g(𝒙)=g\left(x _ {1}, \ldots, x _ {k}\right): ℝ^{k} \rightarrow ℝ$. The vector derivative is

$$
    \frac{\partial}{\partial 𝒙} g(𝒙)=\left(\begin{array}{c}
    \frac{\partial}{\partial x _ {1}} g(𝒙) \cr
    \vdots \cr
    \frac{\partial}{\partial x _ {k}} g(𝒙)
    \end{array}\right)
$$

and

$$
    \frac{\partial}{\partial 𝒙^{\prime}} g(𝒙)=\left(\begin{array}{lll}
    \frac{\partial}{\partial x _ {1}} g(𝒙) & \cdots & \frac{\partial}{\partial x _ {k}} g(𝒙)
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\frac{\partial}{\partial 𝒙}g(𝒙)$ and $\frac{\partial}{\partial 𝒙^{\prime}}g(𝒙)$ at $𝒙 \in ℝ^{k}$ requires $g : U \to ℝ$ to be defined on an open neighborhood $U \subseteq ℝ^{k}$ of $𝒙$ with all $k$ partial derivatives $\frac{\partial g}{\partial x _ {j}}(𝒙) = \lim _ {h \to 0}\frac{g(𝒙 + h𝒆 _ {j}) - g(𝒙)}{h}$ existing finitely in $ℝ$ (while multivariable chain/product rules additionally require total Fréchet differentiability $g(𝒙 + 𝒉) - g(𝒙) = (\frac{\partial}{\partial 𝒙^{\prime}}g(𝒙))𝒉 + o(\Vert 𝒉\Vert)$ as $𝒉 \to 𝟎$, guaranteed when all partials are continuous near $𝒙$; cf. `hansen_2022_probabilitystatistics :: Definition A.14`). Layout conventions used in `Theorem A.6`: $\frac{\partial}{\partial 𝒙}g(𝒙) \in ℝ^{k \times 1}$ is the column gradient, $\frac{\partial}{\partial 𝒙^{\prime}}g(𝒙) = (\frac{\partial}{\partial 𝒙}g(𝒙))^{\prime} \in ℝ^{1 \times k}$ is the row Jacobian $\mathrm{D}g(𝒙)$ of Magnus and Neudecker (2019, Definition 9.1), for $𝒇 : U \to ℝ^{m}$, $\frac{\partial}{\partial 𝒙}(𝒇(𝒙)^{\prime}) \in ℝ^{k \times m}$ has $(i, j)$ entry $\frac{\partial f _ {j}}{\partial x _ {i}}$ while $\frac{\partial}{\partial 𝒙^{\prime}}𝒇(𝒙) = (\frac{\partial}{\partial 𝒙}𝒇(𝒙)^{\prime})^{\prime} \in ℝ^{m \times k}$ is the Jacobian $(\frac{\partial f _ {i}}{\partial x _ {j}})$, and for a scalar function $\phi : W \to ℝ$ on an open set $W \subseteq ℝ^{k \times r}$ of *unconstrained* matrices $𝑨 = (a _ {i j})$, $\frac{\partial}{\partial 𝑨}\phi(𝑨) \in ℝ^{k \times r}$ denotes the matrix $(\frac{\partial\phi}{\partial a _ {ij}}) _ {1 \le i \le k,\thinspace 1 \le j \le r}$ (related to Magnus and Neudecker's vectorized derivative $\mathrm{D}\phi(𝑨) = \frac{\partial\phi(𝑨)}{\partial(\mathop{\mathrm{vec}}\nolimits 𝑨)^{\prime}}$ by $\mathrm{D}\phi(𝑨) = (\mathop{\mathrm{vec}}\nolimits\frac{\partial\phi}{\partial 𝑨})^{\prime}$).

**Note.** Section A.20 Matrix Calculus. Source passage: Appendix_A/Appendix_A.md, lines 921-937; manuscript p. 974.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
