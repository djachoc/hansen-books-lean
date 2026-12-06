[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.6 mixture probability)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example**: Mixture. Suppose that $X \sim f _ {1}(x)$ with probability $p$ and $X \sim f _ {2}(X)$ with probability ${1}-p$ where the densities $f _ {1}$ and $f _ {2}$ are known. The density of $X$ is

$$
    f(x \mid p)=f _ {1}(x) p+f _ {2}(x)(1-p) .
$$

The log-likelihood function is

$$
    \ell _ {n}(p)=\sum _ {i=1}^{n} \log \left(f _ {1}\left(X _ {i}\right) p+f _ {2}\left(X _ {i}\right)(1-p)\right) .
$$

The F.O.C. for $\widehat{p}$ is

$$
    0=\sum _ {i=1}^{n} \frac{f _ {1}\left(X _ {i}\right)-f _ {2}\left(X _ {i}\right)}{f _ {1}\left(X _ {i}\right) \widehat{p}+f _ {2}\left(X _ {i}\right)(1-\widehat{p})} .
$$

This does not have an algebraic solution. Instead, $\widehat{p}$ must be found numerically.

The log-likelihood is displayed in Figure 10.5 for $f _ {1}(x)=\phi(x-1)$ and $f _ {2}(x)=\phi(x+1)$ and given three data points $\lbrace-1, 0.5, 1.5\rbrace$. The maximizer $\widehat{p}=0.69$ is marked as the MLE.

**Note (printed slip).** In the opening sentence, 'X ~ f₂(X)' prints uppercase X as the density argument; read f₂(x).

**Note (addendum).** Mathematical completion: Assume $f _ {1}(X _ {i}) + f _ {2}(X _ {i}) \gt 0$ for all $i = 1, \dots, n$ and parameter space $\Theta = [0, 1]$ (with $f _ {1}(X _ {i}) \ne f _ {2}(X _ {i})$ for at least one $i$ so $\ell _ {n}$ is non-constant). Since $\ell _ {n}''(p) = -\sum _ {i=1}^{n}\frac{(f _ {1}(X _ {i}) - f _ {2}(X _ {i}))^{2}}{(f _ {1}(X _ {i})p + f _ {2}(X _ {i})(1-p))^{2}} \lt 0$ on $(0, 1)$, $\ell _ {n}$ is strictly globally concave on $[0, 1]$. However, because $[0, 1]$ has boundaries at ${0}$ and ${1}$, an interior root $\widehat{p} \in (0, 1)$ of $\ell _ {n}'(\widehat{p}) = 0$ exists if and only if the one-sided boundary derivatives satisfy $\ell _ {n}'(0+) = \sum _ {i=1}^{n}\frac{f _ {1}(X _ {i}) - f _ {2}(X _ {i})}{f _ {2}(X _ {i})} \gt 0$ and $\ell _ {n}'(1-) = \sum _ {i=1}^{n}\frac{f _ {1}(X _ {i}) - f _ {2}(X _ {i})}{f _ {1}(X _ {i})} \lt 0$ (for the plotted data $\lbrace-1, 0.5, 1.5\rbrace$ with $f _ {1}(x) = \phi(x-1)$ and $f _ {2}(x) = \phi(x+1)$, $\ell _ {n}'(0+) \approx 19.94 \gt 0 \gt \ell _ {n}'(1-) \approx -4.81$, yielding unique interior maximizer $\widehat{p} \approx 0.6885$); if $\ell _ {n}'(0+) \le 0$ then $\widehat{p} = 0$, and if $\ell _ {n}'(1-) \ge 0$ then $\widehat{p} = 1$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 373-393; manuscript p. 200.
