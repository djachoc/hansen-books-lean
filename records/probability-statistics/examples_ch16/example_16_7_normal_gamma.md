[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.7 Normal-Gamma)

**Depends on:** Definition (16.6 normal-gamma distribution), Example (16.7 Normal), Example (16.7 Gamma)

**Statement.**
**Example**: Normal-Gamma

$$
    \begin{aligned}
    & \mathop{\mathrm{NormalGamma}}\nolimits\left(\mu _ {1}, \lambda _ {1}, \alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{NormalGamma}}\nolimits\left(\mu _ {2}, \lambda _ {2}, \alpha _ {2}, \beta _ {2}\right) \cr
    & =\mathrm{N}\left(\mu _ {1}, 1 /\left(\lambda _ {1} \nu\right)\right) \times \mathrm{N}\left(\mu _ {2}, 1 /\left(\lambda _ {2} \nu\right)\right) \times \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {2}, \beta _ {2}\right) \cr
    & \propto \mathrm{N}\left(\frac{\lambda _ {1} \mu _ {1}+\lambda _ {2} \mu _ {2}}{\lambda _ {1}+\lambda _ {2}}, \frac{1}{\left(\lambda _ {1}+\lambda _ {2}\right) \nu}\right) \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}+\alpha _ {2}-1, \beta _ {1}+\beta _ {2}\right) \cr
    & =\mathop{\mathrm{NormalGamma}}\nolimits\left(\frac{\lambda _ {1} \mu _ {1}+\lambda _ {2} \mu _ {2}}{\lambda _ {1}+\lambda _ {2}}, \lambda _ {1}+\lambda _ {2}, \alpha _ {1}+\alpha _ {2}-1, \beta _ {1}+\beta _ {2}\right) .
    \end{aligned}
$$

**Note (addendum).** The printed joint product uses gamma shape $\alpha _ 1+\alpha _ 2-1$ and rate $\beta _ 1+\beta _ 2$. Completing the square in the two normal kernels contributes a precision-dependent factor, giving shape $\alpha _ 1+\alpha _ 2-1/2$ and an additional rate term $\lambda _ 1\lambda _ 2(\mu _ 1-\mu _ 2)^2/[2(\lambda _ 1+\lambda _ 2)]$.

**Note (addendum).** Mathematical completion: Assume $\mu _ {1}, \mu _ {2} \in ℝ$, $\lambda _ {1}, \lambda _ {2}, \alpha _ {1}, \alpha _ {2}, \beta _ {1}, \beta _ {2} \gt 0$, and $\alpha _ {1} + \alpha _ {2} \gt 1/2$ on $(x, \nu) \in ℝ \times (0, \infty)$. Because $\nu$ is part of the joint argument $(x, \nu)$ rather than a fixed constant, applying `Example (16.7 Normal)` conditionally on $\nu$ with precisions $\nu _ {i} = \lambda _ {i}\nu$ retains both the $\nu$-dependent prefactor $\sqrt{\lambda _ {1}\nu}\sqrt{\lambda _ {2}\nu}/\sqrt{(\lambda _ {1} + \lambda _ {2})\nu} = \sqrt{\lambda _ {1}\lambda _ {2}/(\lambda _ {1} + \lambda _ {2})}\thinspace\nu^{1/2}$ and the quadratic remainder $\exp(-\nu\frac{\lambda _ {1}\lambda _ {2}(\mu _ {1} - \mu _ {2})^{2}}{2(\lambda _ {1} + \lambda _ {2})})$! Multiplying these $\nu$-factors into the gamma product $\nu^{\alpha _ {1} + \alpha _ {2} - 2}\exp(-(\beta _ {1} + \beta _ {2})\nu)$ yields $\nu^{(\alpha _ {1} + \alpha _ {2} - 1/2) - 1}\exp(-\bar{\beta}\nu)$ with exact rate $\bar{\beta} = \beta _ {1} + \beta _ {2} + \frac{\lambda _ {1}\lambda _ {2}(\mu _ {1} - \mu _ {2})^{2}}{2(\lambda _ {1} + \lambda _ {2})} \gt 0$ and exact shape $\bar{\alpha} = \alpha _ {1} + \alpha _ {2} - 1/2$ (contrast the printed slip $\alpha _ {1} + \alpha _ {2} - 1$ and $\beta _ {1} + \beta _ {2}$), proving proportionality in $(x, \nu)$ to $\mathop{\mathrm{NormalGamma}}\nolimits(\frac{\lambda _ {1}\mu _ {1} + \lambda _ {2}\mu _ {2}}{\lambda _ {1} + \lambda _ {2}}, \lambda _ {1} + \lambda _ {2}, \alpha _ {1} + \alpha _ {2} - 1/2, \bar{\beta})$ if and only if $\alpha _ {1} + \alpha _ {2} \gt 1/2$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 257-266; manuscript p. 322.
