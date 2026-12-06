[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.14

**Depends on:** Definition A.1

**Statement.**
**Definition A.14** The **partial derivative** of $f(x, y)$ with respect to $x$ is

$$
    \frac{\partial}{\partial x} f(x, y)=\lim _ {h \rightarrow 0} \frac{f(x+h, y)-f(x, y)}{h} .
$$

**Note (addendum).** Mathematical completion: Requires $f$ to be defined on $(x - r, x + r) \times \lbrace y\rbrace$ for some $r \gt 0$ with a finite punctured limit in $ℝ$. Existence of all first partial derivatives at $(x, y)$ does not imply continuity (`Definition A.12`) or total Fréchet differentiability $f(𝒛 + 𝒉) - f(𝒛) = \mathrm{D}f(𝒛)𝒉 + o(\Vert 𝒉\Vert)$ (`HasFDerivAt` in `Mathlib`; Magnus and Neudecker (2019, Definition 5.2) and Magnus and Neudecker (2019, Theorem 5.4)): for example, $f(x, y) = x y/(x^{2} + y^{2})$ for $(x, y) \ne (0, 0)$ and $f(0, 0) = 0$ has $\partial _ {x} f(0, 0) = \partial _ {y} f(0, 0) = 0$ yet is discontinuous at $(0, 0)$, whereas continuity of all first partial derivatives on an open neighborhood of $𝒛$ guarantees total Fréchet differentiability at $𝒛$ (Magnus and Neudecker (2019, Theorem 5.7); Rudin (1976, Theorem 9.21)). For $𝒙 \in ℝ^{k}$, stacking partial derivatives into the column gradient $\frac{\partial}{\partial 𝒙} h(𝒙) := (\partial h/\partial x _ {1}, \dots, \partial h/\partial x _ {k})^{\prime}$ (`hansen_2022_econometrics :: Definition (A.20 vector derivative)`) yields the linear and quadratic derivative rules $\frac{\partial}{\partial 𝒙}(𝒂^{\prime}𝒙) = \frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝒂) = 𝒂$ and $\frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝑨𝒙) = (𝑨 + 𝑨^{\prime})𝒙$ for $𝒂 \in ℝ^{k}$ and $𝑨 \in ℝ^{k \times k}$, since $\frac{\partial}{\partial x _ {m}}\sum _ {i,j=1}^{k} a _ {ij}x _ {i}x _ {j} = \sum _ {j=1}^{k}(a _ {mj} + a _ {jm})x _ {j}$ (`hansen_2022_econometrics :: Theorem A.6`; Magnus and Neudecker (2019, Section 9.9) and Magnus and Neudecker (2019, Section 9.10)).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 134-138; manuscript p. 375.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
