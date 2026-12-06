[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.7 Gamma)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
**Example**: Gamma

$$
    \begin{aligned}
    \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {2}, \beta _ {2}\right) & \propto x^{\alpha _ {1}-1} \exp \left(-x \beta _ {1}\right) x^{\alpha _ {2}-1} \exp \left(-x \beta _ {2}\right) \cr
    & =x^{\alpha _ {1}+\alpha _ {2}-2} \exp \left(-x\left(\beta _ {1}+\beta _ {2}\right)\right) \cr
    & \propto \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}+\alpha _ {2}-1, \beta _ {1}+\beta _ {2}\right)
    \end{aligned}
$$

if $\alpha _ {1}+\alpha _ {2}\gt1$.

**Note (addendum).** Mathematical completion: Requires $\alpha _ {1}, \alpha _ {2}, \beta _ {1}, \beta _ {2} \gt 0$ on support $x \in (0, \infty)$; then $\beta _ {1} + \beta _ {2} \gt 0$ holds automatically, and $\alpha _ {1} + \alpha _ {2} \gt 1$ is necessary and sufficient for $\int _ {0}^{\infty} x^{\alpha _ {1}+\alpha _ {2}-2}e^{-(\beta _ {1}+\beta _ {2})x}\thinspace dx = \Gamma(\alpha _ {1} + \alpha _ {2} - 1)/(\beta _ {1} + \beta _ {2})^{\alpha _ {1} + \alpha _ {2} - 1} \lt \infty$ (`Theorem A.28`), with exact product identity $\mathop{\mathrm{gamma}}\nolimits(\alpha _ {1}, \beta _ {1})\mathop{\mathrm{gamma}}\nolimits(\alpha _ {2}, \beta _ {2}) = \frac{\beta _ {1}^{\alpha _ {1}}\beta _ {2}^{\alpha _ {2}}\Gamma(\alpha _ {1}+\alpha _ {2}-1)}{\Gamma(\alpha _ {1})\Gamma(\alpha _ {2})(\beta _ {1}+\beta _ {2})^{\alpha _ {1}+\alpha _ {2}-1}}\mathop{\mathrm{gamma}}\nolimits(\alpha _ {1} + \alpha _ {2} - 1, \beta _ {1} + \beta _ {2})$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 230-240; manuscript p. 321.
