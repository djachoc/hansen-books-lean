[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.6 Newton eigenvalue modification)

**Depends on:** Procedure (12.6 multivariate Newton minimization)

**Statement.**
One method is to bound or modify the eigenvalues of $𝑯$. A simple solution is to replace the eigenvalues by their absolute values. A method that implements this is as follows. Calculate $\lambda _ {\text {min }}(𝑯)$. If it is positive no modification is necessary. Otherwise, calculate the spectral decomposition

$$
    𝑯=𝑸^{\prime} \Lambda 𝑸
$$

where $𝑸$ is the matrix of eigenvectors of $𝑯$ and $\Lambda=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1}, \ldots, \lambda _ {m}\right\rbrace$ the associated eigenvalues. Define the function

$$
    c(\lambda)=\frac{1}{\vert\lambda\vert} \mathbb{1}\lbrace\lambda \neq 0\rbrace .
$$

This inverts the absolute value of $\lambda$ if $\lambda$ is non-zero, otherwise equals zero. Set

$$
    \begin{aligned}
    \Lambda^{\ast} & =\mathop{\mathrm{diag}}\nolimits\left\lbrace c\left(\lambda _ {1}\right), \ldots, c\left(\lambda _ {m}\right)\right\rbrace \cr
    𝑯^{\ast-1} & =𝑸^{\prime} \Lambda^{\ast} 𝑸 .
    \end{aligned}
$$

$𝑯^{\ast-1}$ can be defined for all Hessians $𝑯$ and is positive semi-definite. $𝑯^{\ast-1}$ can be used in place of $𝑯^{-1}$ in the Newton iteration sequence.

**Note (printed slip).** Under the standard convention that the eigenvectors form the columns of Q (as in MATLAB eig, R eigen, and Appendix A of Econometrics), the spectral decomposition and modified inverse are H = QΛQ′ and H*⁻¹ = QΛ\*Q′; writing Q′ΛQ and Q′Λ\*Q places the eigenvectors in the rows of Q.

**Note (addendum).** Mathematical completion: First, the real spectral decomposition $𝑯 = 𝑸\boldsymbol{\Lambda}𝑸^{\prime}$ requires $𝑯$ to be symmetric ($f \in C^{2}$) and $𝑸$ to be chosen *orthogonal* ($𝑸^{\prime}𝑸 = 𝑸𝑸^{\prime} = 𝑰 _ {m}$, Horn and Johnson (2012, Theorem 4.1.5); `hansen_2022_econometrics :: Theorem A.2` and `hansen_2022_econometrics :: Result (A.9 spectral decomposition of a symmetric matrix inverse)`). Second, the stated rule $c(\lambda) = \vert\lambda\vert^{-1}\mathbb{1}\lbrace\lambda \ne 0\rbrace$ has two serious pathologies near zero eigenvalues: (1) if $\lambda _ {k} = 0$ and $0 \ne g _ {i} \in \ker(𝑯 _ {i})$ (for instance, $m = 1$ and $f(x) = \frac{1}{3}x^{3} - x$ at $x _ {1} = 0$, where $g _ {1} = -1$ and $H _ {1} = 0$), then $𝑯 _ {i}^{\ast-1}g _ {i} = 0$ and the algorithm freezes permanently at a non-stationary point; (2) as $\vert\lambda _ {k}\vert \to 0^{+}$, $c(\lambda _ {k}) = \vert\lambda _ {k}\vert^{-1} \to +\infty$ is discontinuous at ${0}$ and produces unbounded, ill-conditioned steps near $\lbrace\det 𝑯(x) = 0\rbrace$. Standard modifications (Gill et al. (1981); Nocedal and Wright (2006, Section 3.4)) either floor small eigenvalues using ${\delta \gt 0}$ via $\tilde{c}(\lambda) = \max(\vert\lambda\vert, \delta)^{-1}$ — making $\widetilde{𝑯} _ {i}^{-1} \gt 0$ strictly positive definite with $g _ {i}^{\prime}(-\widetilde{𝑯} _ {i}^{-1}g _ {i}) \le -(\Vert 𝑯 _ {i}\Vert _ {\mathrm{op}} \vee \delta)^{-1}\Vert g _ {i}\Vert _ {2}^{2} \lt 0$ for all $g _ {i} \ne 0$ — or add a Levenberg–Marquardt / ridge shift $𝑯 _ {i} + \tau _ {i}𝑰 _ {m} \gt 0$ with $\tau _ {i} \gt \max(0, -\lambda _ {\min}(𝑯 _ {i}))$ (Horn and Johnson (2012, Theorem 4.1.10); cf. `hansen_2022_econometrics :: Result (29.5 full rank of ridge inverse)`).

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 471-492; manuscript p. 261.

**Note (references).** (1) Gill, Philip E., Walter Murray, and Margaret H. Wright (1981): *Practical Optimization*, Academic Press. · [ISBN 0-12-283950-1](https://openlibrary.org/isbn/0122839501) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Nocedal, Jorge and Stephen J. Wright (2006): *Numerical Optimization*, Second Edition, Springer. · [DOI 10.1007/978-0-387-40065-5](https://doi.org/10.1007/978-0-387-40065-5)
