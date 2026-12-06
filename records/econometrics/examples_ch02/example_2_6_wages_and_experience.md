[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.6 wages and experience)

**Depends on:** Definition (2.6 conditional density), Definition (2.6 conditional expectation from a density)

**Statement.**
As an example, take $Y=\log(\mathit{wage})$ and $X=\mathit{experience}$, the latter the number of years of potential labor market experience ${ }^{8}$. The contours of their joint density are plotted in Figure 2.4(a) for the population of white men with 12 years of education.

For example, take the density contours in Figure 2.4(a) and slice through the contour plot at a specific value of *experience*, and then renormalize the slice so that it is a proper density. This gives us the conditional density of $\log(\mathit{wage})$ for white men with 12 years of education and this level of experience. We do this for three levels of *experience* (5, 10, and 25 years), and plot these densities in Figure 2.4(b). We can see that the distribution of wages shifts to the right and becomes more diffuse as experience increases.

*[Figure 2.4: image not reproduced; see manuscript p. 20.]*

(a) Joint Density of Log Wage and Experience    (b) Conditional Density of Log Wage given Experience
Figure 2.4: Log Wage and Experience

In Figure 2.4(a) the CEF of $\log(\mathit{wage})$ given *experience* is plotted as the solid line. We can see that the CEF is a smooth but nonlinear function. The CEF is initially increasing in *experience*, flattens out around $\mathit{experience}=30$, and then decreases for high levels of experience.

${ }^{8}$ As there is no direct measure for experience, we instead define *experience* as $\mathit{age}-\mathit{education}-6$

**Note.** Section 2.6 Continuous Variables. Source passage: Ch_02/Ch_02.md, lines 266-266, 281-281, 283-286, 299-299, 2170-2170; manuscript p. 19-20.
