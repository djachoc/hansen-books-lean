[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.12 Example 1 continued)

**Depends on:** Example (4.4 Example 1), Example (4.7 Example 1 continued), Definition 4.12, Definition 4.13

**Statement.**
**Example 1**: (continued). The cross moment is

$$
    𝔼[X Y]=1 \times 1 \times 0.4+1 \times 2 \times 0.1+2 \times 1 \times 0.2+2 \times 2 \times 0.3=2.2 .
$$

The covariance is

$$
    \mathop{\mathrm{cov}}\nolimits(X, Y)=𝔼[X Y]-𝔼[X] 𝔼[Y]=2.2-1.5 \times 1.4=0.1
$$

and correlation

$$
    \mathop{\mathrm{corr}}\nolimits(X, Y)=\frac{\mathop{\mathrm{cov}}\nolimits(X, Y)}{\sqrt{\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y]}}=\frac{0.1}{\sqrt{0.25 \times 0.24}}=0.41 .
$$

This is a high correlation. As might be expected, the number of pizza slices and drinks purchased are positively and meaningfully correlated.

**Note (addendum).** Mathematical completion: In exact form, $\mathop{\mathrm{corr}}\nolimits(X, Y) = \frac{1/10}{\sqrt{(1/4)(6/25)}} = \frac{1}{\sqrt{6}} = \frac{\sqrt{6}}{6} \approx 0.408248$, which rounds to ${0.41}$ at two decimal places.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 677-695; manuscript p. 92.
