[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.4 exponential population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The log density is $\log f(x \mid \lambda)=-\log \lambda-x / \lambda$ which has expected value

$$
    \ell(\lambda)=𝔼[\log f(X \mid \lambda)]=𝔼[-\log \lambda-X / \lambda]=-\log \lambda-\frac{𝔼[X]}{\lambda}=-\log \lambda-\frac{\lambda _ {0}}{\lambda} .
$$

The first order condition for maximization is $-\lambda^{-1}+\lambda _ {0} \lambda^{-2}=0$ which has the unique solution $\lambda=\lambda _ {0}$. The second order condition is negative so this is a maximum. This shows that the true parameter $\lambda _ {0}$ is the maximizer of $𝔼[\log f(X \mid \lambda)]$.

**Note (addendum).** Mathematical completion: Assumes $\lambda \in \Theta = (0, \infty)$ and $\lambda _ {0} \gt 0$. Because $\ell''(\lambda) = \lambda^{-3}(\lambda - 2\lambda _ {0})$ becomes strictly positive for $\lambda \gt 2\lambda _ {0}$, $\ell$ is not globally concave on $(0, \infty)$; global maximization at $\lambda _ {0}$ follows from $\ell'(\lambda) = \lambda^{-2}(\lambda _ {0} - \lambda)$ being strictly positive on $(0, \lambda _ {0})$ and strictly negative on $(\lambda _ {0}, \infty)$, which in fact holds under *any* true distribution on $[0, \infty)$ with finite positive mean $\lambda _ {0} = 𝔼[X] \gt 0$ (Gourieroux, Monfort, and Trognon (1984, Property 4)).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 184-190; manuscript p. 196.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)
