[Econometrics: records](../README.md) / [`examples_ch21`](README.md)

### Example (21.8 Head Start simple RDD regression)

**Depends on:** Example (21.2 Head Start application), Example (21.5 Head Start baseline RDD estimate), Definition (21.8 simple rectangular-kernel RDD estimator)

**Statement.**
To illustrate, take the Head Start sample. For the normalized Triangular kernel we had used a bandwidth of $h=8$. This is consistent with a bandwidth of $h=8 \sqrt{3} \simeq 13.8$ for the unnormalized Rectangular kernel. We took the subsample of 482 with poverty rates in the interval $59.1984 \pm 13.8=[45.4,72.0]$ and estimated equation (21.4) by least squares. The estimates are

$$
    \widehat{Y}=\underset{(9.13)}{-3.11}+\underset{(0.17)}{0.11} X+\underset{(0.23)}{0.18}(X-59.2) D-\underset{(1.06)}{2.20} D . \qquad (21.5)
$$

The point estimate -2.2 of the conditional ATE is larger than those reported in Table 21.1 but within sampling variation. The standard error for the effect is also larger, consistent with our expectation that the rectangular kernel estimator is less accurate.

**Referenced equations:**

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

**Note (printed slip).** The subsample interval calculation prints $59.1984 \pm 13.8=[45.4,72.0]$; read $[45.4,73.0]$ since ${59.1984} + 13.8 = 72.9984$.

**Note (addendum).** Mathematical completion: Matching the normalized bandwidth $h = 8$ to the unnormalized Rectangular kernel $K _ {0}(v) = \frac{1}{2}\mathbb{1}\lbrace\vert v\vert \le 1\rbrace$ (`Definition (19.3 common normalized second-order kernels)`, $\sigma _ {0} = 1/\sqrt{3}$) gives $h _ {0} = 8\sqrt{3} \approx 13.8564$ (rounded to ${13.8}$; note also that (21.5) prints $(X - 59.2)D$, whereas exact algebraic equivalence with (21.2) requires centering at the exact cut-off $c = 59.1984$, a shift of $0.0016\widehat{\beta} _ {3} \approx 0.0003$). While the Rectangular kernel loses only $(\vert\sigma _ {K^{\ast},\mathrm{rect}}^{2}\vert R _ {K,\mathrm{rect}}^{\ast2})^{1/5}/(\vert\sigma _ {K^{\ast},\mathrm{tri}}^{2}\vert R _ {K,\mathrm{tri}}^{\ast2})^{1/5} - 1 = (125/108)^{1/5} - 1 \approx 3.0{\char"25}$ in theoretical root AMSE at each kernel's *own* AMSE-optimal bandwidth, equalizing unit-variance bandwidths at $h = 8$ gives a larger boundary asymptotic variance ratio $R _ {K,\mathrm{rect}}^{\ast}/R _ {K,\mathrm{tri}}^{\ast} = (4/\sqrt{3})/(4\sqrt{6}/5) = 5\sqrt{2}/6 \approx 1.1785$ ($\approx +8.6{\char"25}$ in asymptotic SE), and uniform weighting additionally exposes $s(\widehat{\theta}) = 1.06$ (vs ${0.71}$) to high-variance counties near the window endpoints that receive near-zero Triangular weight.

**Note.** Section 21.8 A Simple RDD Estimator. Source passage: Ch_21/Ch_21.md, lines 249-255; manuscript p. 755.
