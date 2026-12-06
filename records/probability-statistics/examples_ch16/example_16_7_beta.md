[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.7 Beta)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
**Example**: Beta

$$
    \begin{aligned}
    \mathop{\mathrm{beta}}\nolimits\left(\alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{beta}}\nolimits\left(\alpha _ {2}, \beta _ {2}\right) & \propto x^{\alpha _ {1}-1}(1-x)^{\beta _ {1}-1} x^{\alpha _ {2}-1}(1-x)^{\beta _ {2}-1} \cr
    & =x^{\alpha _ {1}+\alpha _ {2}-1}(1-x)^{\beta _ {1}+\beta _ {2}-1} \cr
    & \propto \mathop{\mathrm{beta}}\nolimits\left(\alpha _ {1}+\alpha _ {2}, \beta _ {1}+\beta _ {2}\right) .
    \end{aligned}
$$

**Note (addendum).** The second row gives the exponents $\alpha _ 1+\alpha _ 2-1$ and $\beta _ 1+\beta _ 2-1$. Adding the exponents in the first row gives each sum minus two, so the beta parameters in the last row are each one too large.

**Note (addendum).** Mathematical completion: Note a printed exponent typo in the first inline equation (`Note (printed slip)`): multiplying $x^{\alpha _ {1}-1}(1-x)^{\beta _ {1}-1}$ by $x^{\alpha _ {2}-1}(1-x)^{\beta _ {2}-1}$ gives $x^{\alpha _ {1}+\alpha _ {2}-2}(1-x)^{\beta _ {1}+\beta _ {2}-2} = x^{(\alpha _ {1}+\alpha _ {2}-1)-1}(1-x)^{(\beta _ {1}+\beta _ {2}-1)-1}$ (not $-1$). For proper $\mathop{\mathrm{beta}}\nolimits(\alpha _ {i}, \beta _ {i})$ densities ($\alpha _ {i} \gt 0, \beta _ {i} \gt 0$, $i = 1, 2$) on $x \in (0, 1)$, this product kernel is integrable on $(0, 1)$ and proportional to $\mathop{\mathrm{beta}}\nolimits(\alpha _ {1} + \alpha _ {2} - 1, \beta _ {1} + \beta _ {2} - 1)$ if and only if $\alpha _ {1} + \alpha _ {2} \gt 1$ and $\beta _ {1} + \beta _ {2} \gt 1$, with normalizing constant $B(\alpha _ {1} + \alpha _ {2} - 1, \beta _ {1} + \beta _ {2} - 1)/[B(\alpha _ {1}, \beta _ {1})B(\alpha _ {2}, \beta _ {2})]$ (for example, when $\alpha _ {1} = \alpha _ {2} = 1/2$ and $\beta _ {1} = \beta _ {2} = 1$, the product equals $\pi^{-2}x^{-1}$, whose integral over $(0, 1)$ is $+\infty$).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 220-228; manuscript p. 321.
