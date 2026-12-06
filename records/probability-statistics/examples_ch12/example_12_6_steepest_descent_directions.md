[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.6 steepest descent directions)

**Depends on:** Procedure (12.6 steepest descent), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.4(b) displays the gradients $g _ {i}$ of the scaled student t negative log likelihood from nine starting values, with each gradient normalized to have the same length, and each is displayed by an arrow. In this example the gradients have the unusual property that they are nearly vertical, implying that a steepest descent iteration will tend to move mostly the scale parameter $v$ and only minimally $r$. Consequently (in this example) steepest descent will have difficulty finding the minimum.

**Note (addendum).** Mathematical completion: Steepest descent steps in the negative gradient direction $-g _ {i}/\Vert g _ {i}\Vert _ {2}$ (orthogonal to the contour lines of $f(r, v){}$). Here $\vert\frac{\partial f}{\partial v}\vert \gg \vert\frac{\partial f}{\partial r}\vert$ because $v \in [0.1, 0.5]$ has a much smaller numerical scale than $r \in [2.1, 20]$ and, for moderate-to-large $r$, the $t _ {r}$ log-likelihood varies like $O(r^{-1})$ so $\frac{\partial f}{\partial r} = O(r^{-2})$ while $\frac{\partial f}{\partial v} = O(n/v)$. Because Euclidean steepest descent is not invariant under affine coordinate rescaling, the resulting large spectral condition number $\kappa _ {2}(𝑯) = \lambda _ {\max}(𝑯)/\lambda _ {\min}(𝑯) \gg 1$ (Horn and Johnson (2012, Section 5.8)) produces a Kantorovich contraction factor $(\frac{\kappa _ {2} - 1}{\kappa _ {2} + 1})^{2}$ close to ${1}$ and severe orthogonal zigzagging across the narrow $v$-valley.

**Note.** Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 414-414; manuscript p. 260.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
