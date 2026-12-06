[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.10 Normal Mean)

**Depends on:** Result (16.9 marginal posteriors under normal sampling), Definition 16.2, Example (16.9 normal marginal posteriors)

**Statement.**
**Example**: Normal Mean. Consider the normal sampling model with unknown mean $\mu$ and precision $\nu$. The marginal posterior for $\mu$ is scaled student t with mean $\widehat{\mu} _ {\text {Bayes }}$, degrees of freedom $n-1+2 \alpha$, and scale parameter $1 /\left((n+\lambda) \widehat{v} _ {\text {Bayes }}\right)$. Since the student t is a symmetric distribution a HPD credible interval will be symmetric about $\widehat{\mu} _ {\text {Bayes }}$. Thus a $1-\eta$ credible interval equals

$$
    C=\left[\widehat{\mu} _ {\text {Bayes }}-\frac{q _ {1-\eta / 2}}{\sqrt{(n+\lambda) \widehat{v} _ {\text {Bayes }}}}, \quad \widehat{\mu} _ {\text {Bayes }}+\frac{q _ {1-\eta / 2}}{\sqrt{(n+\lambda) \widehat{v} _ {\text {Bayes }}}}\right]
$$

where $q _ {1-\eta / 2}$ is the $1-\eta / 2$ quantile of the student t density with $n-1-2 \alpha$ degrees of freedom. When the prior coefficients $\lambda$ and $\alpha$ are small this is similar to the $1-\eta$ classical (frequentist) confidence interval under normal sampling.

To illustrate, Figure 16.4 displays the posterior density for the mean from Figure 16.2 with $n=10$. The 95\% Bayes credible interval is marked by the horizontal line leading to the arrows to the x-axis. The area under the posterior between these arrows is 95\% and the height of the posterior density at the two endpoints are equal so this is the highest posterior density credible interval. The Bayes estimator (the posterior mean) is marked by the arrow. Also displayed is the MLE and the 95\% classical confidence interval. The latter is marked by the arrows underneath the x-axis. The Bayes credible interval has shorter length than the classical confidence interval because the former utilizes the information in the prior to sharpen inference on the mean.

*[Figure 16.4: image not reproduced; see manuscript p. 329.]*

Figure 16.4: Credible Set for Normal Mean

**Note (printed slip).** The scale parameter and both interval endpoints print $\widehat{v} _ {\mathrm{Bayes}}$ (Latin $v$); read $\widehat{\nu} _ {\mathrm{Bayes}}$, the precision estimator defined in Section 16.9.

**Note (printed slip).** The quantile description gives $n-1-2\alpha$ degrees of freedom where the opening sentence gives $n-1+2\alpha$.

**Note (addendum).** Mathematical completion: Because the standard Student $t _ {r}$ density $g(t) \propto (1 + t^{2}/r)^{-(r + 1)/2}$ ($r \gt 0$; `Definition (3.14 Student t distribution)`) is continuous, even ($g(-t) = g(t){}$), and strictly decreasing in $\vert t\vert$, every nonempty superlevel set of $f(\mu) = \sigma _ {t}^{-1}g((\mu - \widehat{\mu} _ {\mathrm{Bayes}})/\sigma _ {t})$ ($\sigma _ {t} \gt 0$) has the symmetric form $[\widehat{\mu} _ {\mathrm{Bayes}} - c\sigma _ {t}, \widehat{\mu} _ {\mathrm{Bayes}} + c\sigma _ {t}]$, and $ℙ[\vert T _ {r}\vert \le c] = 1 - \eta$ ($\eta \in (0, 1){}$) uniquely determines $c = q _ {1 - \eta/2}$ via $ℙ[T _ {r} \gt c] = \eta/2$ (coinciding here with the equal-tailed credible interval; compare `Result (14.4 exact interval for a normal mean)`). Under the exact posterior update of `Result (16.9 marginal posteriors under normal sampling)`, the degrees of freedom are $r = n + 2\alpha$ and $\widehat{\nu} _ {\mathrm{Bayes}} = \alpha _ {n}/\beta _ {n}$; in Figure 16.4 ($n = 10, \bar{X} _ {10} = 1, \widehat{\sigma} _ {\mathrm{mle}}^{2} = 2$, prior $\mathop{\mathrm{NormalGamma}}\nolimits(0, 3, 2, 2){}$), the printed $t _ {13}$ $95{\char"25}$ HPD interval is $[0.769 - 0.814, 0.769 + 0.814] = [-0.045, 1.583]$ (length ${1.628}$) and the exact $t _ {14}$ $95{\char"25}$ HPD interval is $[-0.046, 1.585]$ (length ${1.631}$), both shorter than the classical $95{\char"25}$ $t _ {9}$ confidence interval $1 \pm 2.262\sqrt{2/9} = [-0.066, 2.066]$ (length ${2.133}$), though under severe prior-data conflict ($\vert\bar{X} _ {n} - \bar{\mu}\vert \gg 1$) the exact rate penalty $\frac{n\lambda}{2(n + \lambda)}(\bar{X} _ {n} - \bar{\mu})^{2}$ in $\beta _ {n}$ inflates $\sigma _ {t}$ and can make the Bayes credible interval wider than the classical $t _ {n-1}$ interval!

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 509-521; manuscript p. 328-329.
