[Econometrics: records](../README.md) / [`examples_ch19`](README.md)

### Example (19.9 rule-of-thumb bandwidth calculation)

**Depends on:** Example (19.2 binned and rolling binned means), Definition (19.9 Rule-of-Thumb bandwidth)

**Statement.**
To illustrate, take the data shown in Figure 19.1. If we fit a $4^{t h}$ order polynomial we find $\widehat{m}(x)=.49+.70 x-.28 x^{2}-.033 x^{3}-.0012 x^{4}$ which implies $\widehat{m}^{\prime \prime}(x)=-.56-.20 x-.014 x^{2}$. Setting $\left[\xi _ {1}, \xi _ {2}\right]=[0,10]$ from the support of $X$ we find $\widehat{B}=0.00889$. The residuals from the polynomial regression have variance $\widehat{\sigma}^{2}=0.0687$. Plugging these into (19.9) we find $h _ {\text {rot }}=0.551$ which is similar that used in Figure 19.1.

**Referenced equations:**

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{n \widehat{B}}\right)^{1 / 5} . \qquad (19.9)
$$

**Note (addendum).** Mathematical completion: Substituting the reported values $\widehat{\sigma}^{2} = 0.0687$, $\xi _ {2} - \xi _ {1} = 10$, $n = 100$, and $\widehat{B} = 0.00889$ into (19.9) reproduces $h _ {\mathrm{rot}} = 0.58\bigl(\frac{0.0687 \times 10}{100 \times 0.00889}\bigr)^{1/5} = 0.58(0.77278)^{1/5} \approx 0.5509 \approx 0.551$ (using the exact Gaussian kernel factor $(8\sqrt{\pi})^{-1/5} \approx 0.5884$ in (19.7) gives ${0.5588}$). Note, however, a printed sign slip in the cubic term of the reported quartic fit: if $\widehat{m}(x) = 0.49 + 0.70x - 0.28x^{2} - 0.033x^{3} - 0.0012x^{4}$ had negative cubic coefficient $-0.033$, then $\widehat{m}''(x) = -0.56 - 0.198x - 0.0144x^{2} \le -0.56$ for every $x \in [0, 10]$, which would force $(\frac{1}{2}\widehat{m}''(X _ {i}))^{2} \ge (-0.28)^{2} = 0.0784$ for every observation on the support $[0, 10]$ and make $\widehat{B} = 0.00889$ algebraically impossible; reading $+0.033x^{3}$ gives $\widehat{m}''(x) = -0.56 + 0.198x - 0.0144x^{2}$, for which $\frac{1}{10}\int _ {0}^{10}(\frac{1}{2}\widehat{m}''(x))^{2}\thinspace dx \approx 0.00958$, matching the sample average $\widehat{B} = 0.00889$ on the ${100}$ draws in $[0, 10]$.

**Note.** Section 19.9 Reference Bandwidth. Source passage: Ch_19/Ch_19.md, lines 376-376; manuscript p. 682.
