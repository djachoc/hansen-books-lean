[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)

**Depends on:** Definition (A.4 scalar product vector inner product and orthogonality), Definition (A.22 vector norm and seminorm)

**Statement.**
The typical norm used for Euclidean space $ℝ^{m}$ is the **Euclidean norm**

$$
    \Vert 𝒂\Vert=\left(𝒂^{\prime} 𝒂\right)^{1 / 2}=\left(\sum _ {i=1}^{m} \mkern0mu a _ {i}^{2}\right)^{1 / 2} .
$$

An alternative norm is the $p$-norm (for $p \geq 1$ )

$$
    \Vert 𝒂\Vert _ {p}=\left(\sum _ {i=1}^{m}\left\vert a _ {i}\right\vert^{p}\right)^{1 / p} .
$$

Special cases include the Euclidean norm $(p=2)$, the 1-norm

$$
    \Vert 𝒂\Vert _ {1}=\sum _ {i=1}^{m}\left\vert a _ {i}\right\vert
$$

and the sup-norm

$$
    \Vert 𝒂\Vert _ {\infty}=\max \left(\left\vert a _ {1}\right\vert, \ldots,\left\vert a _ {m}\right\vert\right) .
$$

For real numbers $(m=1)$ these norms coincide.

**Note (addendum).** Mathematical completion: Verification that $\Vert\cdot\Vert _ {p}$ ($1 \le p \lt \infty$) and $\Vert\cdot\Vert _ {\infty}$ satisfy all three axioms of `Definition (A.22 vector norm and seminorm)` on $ℝ^{m}$ ($m \ge 1$; on $ℂ^{m}$, write the Euclidean norm as $(𝒂^{\ast}𝒂)^{1/2} = (\sum _ {i=1}^{m}\vert a _ {i}\vert^{2})^{1/2}$ rather than $(𝒂^{\prime}𝒂)^{1/2}$; Horn and Johnson (2012, Eq. (5.2.4))): homogeneity $\Vert c𝒂\Vert _ {p} = (\sum _ {i=1}^{m}\vert c\vert^{p}\vert a _ {i}\vert^{p})^{1/p} = \vert c\vert\thinspace\Vert 𝒂\Vert _ {p}$ (and $\Vert c𝒂\Vert _ {\infty} = \vert c\vert\thinspace\Vert 𝒂\Vert _ {\infty}$) and definiteness $\Vert 𝒂\Vert _ {p} = 0 \iff \vert a _ {i}\vert = 0\mkern5mu \forall i \iff 𝒂 = 𝟎$ hold directly, while the triangle inequality $\Vert 𝒂 + 𝒃\Vert _ {p} \le \Vert 𝒂\Vert _ {p} + \Vert 𝒃\Vert _ {p}$ is Minkowski's inequality (`Result (Minkowski's Inequality B.13)`) for $1 \le p \lt \infty$ and $\max _ {i}\vert a _ {i} + b _ {i}\vert \le \max _ {i}(\vert a _ {i}\vert + \vert b _ {i}\vert) \le \Vert 𝒂\Vert _ {\infty} + \Vert 𝒃\Vert _ {\infty}$ for $p = \infty$ (moreover, $\Vert 𝒂\Vert _ {\infty} \le \Vert 𝒂\Vert _ {p} \le m^{1/p}\Vert 𝒂\Vert _ {\infty}$ yields $\lim _ {p \to \infty}\Vert 𝒂\Vert _ {p} = \Vert 𝒂\Vert _ {\infty}$). The condition $p \ge 1$ is essential: for $0 \lt p \lt 1$, $\Vert\cdot\Vert _ {p}$ violates the triangle inequality when $m \ge 2$ (e.g., $\Vert(1, 0)^{\prime} + (0, 1)^{\prime}\Vert _ {1/2} = 4 \gt 2 = \Vert(1, 0)^{\prime}\Vert _ {1/2} + \Vert(0, 1)^{\prime}\Vert _ {1/2}$).

**Note.** Section A.22 Vector Norms. Source passage: Appendix_A/Appendix_A.md, lines 1071-1095; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
