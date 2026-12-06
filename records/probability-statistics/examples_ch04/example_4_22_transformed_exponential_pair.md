[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.22 transformed exponential pair)

**Depends on:** Theorem 4.24, Definition 4.22

**Statement.**
**Example**: Let $X _ {1}$ and $X _ {2}$ be independent with densities $e^{-x _ {1}}$ and $e^{-x _ {2}}$. Take the transformation $Y _ {1}=X _ {1}$ and $Y _ {2}=X _ {1}+X _ {2}$. The inverse transformation is $X _ {1}=Y _ {1}$ and $X _ {2}=Y _ {2}-Y _ {1}$ with derivative matrix

$$
    \frac{\partial}{\partial y^{\prime}} h(y)=\left(\begin{array}{cc}
    1 & 0 \cr
    -1 & 1
    \end{array}\right) .
$$

Thus $J=1$. The support for $Y$ is $\left\lbrace0 \leq Y _ {1} \leq Y _ {2}\lt\infty\right\rbrace$. The joint density is therefore

$$
    f _ {Y}(y)=e^{-y _ {2}} \mathbb{1}\left\lbrace y _ {1} \leq y _ {2}\right\rbrace .
$$

We can calculate the marginal density of $Y _ {2}$ by integrating over $Y _ {1}$. This is

$$
    f _ {2}\left(y _ {2}\right)=\int _ {0}^{\infty} e^{-y _ {2}} \mathbb{1}\left\lbrace y _ {1} \leq y _ {2}\right\rbrace d y _ {1}=\int _ {0}^{y _ {2}} e^{-y _ {2}} d y _ {1}=y _ {2} e^{-y _ {2}}
$$

on $y _ {2} \in ℝ$. This is a gamma density with parameters $\alpha=2, \beta=1$.

**Note (printed slip).** The conclusion writes f₂(y₂) = y₂ e^{−y₂} “on y₂ ∈ ℝ,” whereas the support 0 ≤ Y₁ ≤ Y₂ < ∞ gives f₂(y₂) = y₂ e^{−y₂} for y₂ ≥ 0 and 0 for y₂ < 0.

**Note (addendum).** Mathematical completion: Because $X _ {1}, X _ {2}$ have joint density $f _ {X}(x _ {1}, x _ {2}) = e^{-x _ {1} - x _ {2}}\mathbb{1}\lbrace x _ {1} \gt 0, x _ {2} \gt 0\rbrace$ on $U = (0, \infty)^{2}$ (`Definition (3.9 exponential distribution)` and `Theorem 4.2`), the linear diffeomorphism $(y _ {1}, y _ {2}) = (x _ {1}, x _ {1} + x _ {2})$ maps $U$ onto the open wedge $V = \lbrace(y _ {1}, y _ {2}) \in ℝ^{2} : 0 \lt y _ {1} \lt y _ {2}\rbrace$; thus by `Theorem 4.24` the full joint density on $ℝ^{2}$ must retain $y _ {1} \ge 0$ (or $y _ {1} \gt 0$) as well as $y _ {1} \le y _ {2}$, namely $f _ {Y}(y _ {1}, y _ {2}) = e^{-y _ {2}}\mathbb{1}\lbrace0 \le y _ {1} \le y _ {2}\rbrace$, which explains why integrating $f _ {Y}(y _ {1}, y _ {2})$ over $y _ {1} \in (-\infty, \infty)$ truncates below at $y _ {1} = 0$ for $y _ {2} \ge 0$ and vanishes for $y _ {2} \lt 0$ (`Definition (3.17 gamma distribution)`).

**Note.** Sections 3.9 and 3.17 give the exponential and gamma parameterizations. Section 4.22 Multivariate Transformations. Source passage: Ch_04/Ch_04.md, lines 1324-1345; manuscript p. 104.
