[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.8 log normal)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.2 transformed sample mean)

**Statement.**
**Example**: Log Normal. The density is $f\left(x \mid \theta, v^{2}\right)=\frac{1}{\sqrt{2 \pi v^{2}}} x^{-1} \exp \left(-(\log x-\theta)^{2} / 2 v^{2}\right)$. Moments of $X$ can be calculated and matched to find estimators of $\theta$ and $v^{2}$. A simpler (and preferred) method is use the property that $\log X \sim \mathrm{\nobreakspace N}\left(\theta, v^{2}\right)$. Hence the mean and variance are $\theta$ and $v^{2}$, so moment estimators are the sample mean and variance of $\log X$. Thus

$$
    \begin{aligned}
    \widehat{\theta} & =\frac{1}{n} \sum _ {i=1}^{n} \log X _ {i} \cr
    \widehat{v}^{2} & =\frac{1}{n-1} \sum _ {i=1}^{n}\left(\log X _ {i}-\widehat{\theta}\right)^{2} .
    \end{aligned}
$$

Using the wage data we find $\widehat{\theta}=3.2$ and $\widehat{v}^{2}=0.43$.

**Note (addendum).** Mathematical completion: Requires support $x \gt 0$, $v^{2} \gt 0$ (`Definition (3.22 lognormal distribution)`), and $n \ge 2$ for $\widehat{v}^{2}$. Matching the sample mean and variance of $\log X$ is preferred over matching raw moments of $X$ ($𝔼[X] = e^{\theta + v^{2}/2}$, $𝔼[X^{2}] = e^{2\theta + 2v^{2}}$ by `Result (3.22 lognormal moments)`) because $(\widehat{\theta}, \frac{n-1}{n}\widehat{v}^{2})$ coincides with the exact lognormal MLE and attains the Cramér-Rao lower bound $\mathop{\mathrm{diag}}\nolimits(v^{2}, 2v^{4})$ (Newey and McFadden (1994, Theorem 5.1)), whereas raw-moment estimators depend on $X^{2}$ whose variance $e^{4\theta + 4v^{2}}(e^{4v^{2}} - 1)$ grows exponentially in $v^{2}$.

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 612-621; manuscript p. 235-236.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
