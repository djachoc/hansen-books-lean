[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.11 transformation Jacobian)

**Depends on:** none

**Statement.**
In this section we derive the Cramér-Rao bound for the transformation $\beta=h(\theta)$.
Set $𝑯=\frac{\partial}{\partial \theta} h\left(\theta _ {0}\right)^{\prime}$.

**Note (addendum).** Mathematical completion: For $\theta \in \Theta \subseteq ℝ^{m}$ with $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $h : \Theta \to ℝ^{\ell}$ Fréchet differentiable at $\theta _ {0}$, $𝑯 = \left.\frac{\partial}{\partial \theta}h(\theta)'\right\vert _ {\theta=\theta _ {0}}$ denotes the $m \times \ell$ transposed Jacobian matrix with $(j, k)$ entry $𝑯 _ {jk} = \frac{\partial h _ {k}}{\partial \theta _ {j}}(\theta _ {0})$, so $𝑯' = \left.\frac{\partial}{\partial \theta'}h(\theta)\right\vert _ {\theta=\theta _ {0}}$ is the standard $\ell \times m$ Jacobian matrix $Dh(\theta _ {0})$ and $n^{-1}𝑯'ℐ _ {\theta}^{-1}𝑯$ has dimension $\ell \times \ell$ (Bickel, Klaassen, Ritov, and Wellner (1993, Proposition 2.3.1)).

**Note.** The derivative is taken at the true parameter. Its transpose enters the lower bound in Theorem 10.7. Section 10.11 Cramér-Rao Bound for Functions of Parameters. Source passage: Ch_10/Ch_10.md, lines 748-749; manuscript p. 208.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739)
