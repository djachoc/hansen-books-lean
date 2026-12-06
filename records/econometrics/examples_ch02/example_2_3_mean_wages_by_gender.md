[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.3 mean wages by gender)

**Depends on:** Definition (2.2 expectation)

**Statement.**
We saw in Figure 2.1(b) the density of log wages. Is this distribution the same for all workers, or does the wage distribution vary across subpopulations? To answer this question, we can compare wage distributions for different groups – for example, men and women. To investigate, we plot in Figure 2.2(a) the densities of log wages for U.S. men and women. We can see that the two wage densities take similar shapes but the density for men is somewhat shifted to the right.

The values 3.05 and 2.81 are the mean log wages in the subpopulations of men and women workers. They are called the **conditional expectation** (or **conditional mean**) of log wages given gender. We can write their specific values as

$$
    \begin{gathered}
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]=3.05 \cr
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}]=2.81 .
    \end{gathered}
$$

We call these expectations "conditional" as they are conditioning on a fixed value of the variable *gender*. While you might not think of a person's gender as a random variable, it is random from the viewpoint of econometric analysis. If you randomly select an individual, the gender of the individual is unknown and thus random. (In the population of U.S. workers, the probability that a worker is a woman happens to be 43\%.) In observational data, it is most appropriate to view all measurements as random variables, and the means of subpopulations are then conditional means.

It is important to mention at this point that we in no way attribute causality or interpretation to the difference in the conditional expectation of log wages between men and women. There are multiple potential explanations.

As the two densities in Figure 2.2(a) appear similar, a hasty inference might be that there is not a meaningful difference between the wage distributions of men and women. Before jumping to this conclusion let us examine the differences in the distributions more carefully. As we mentioned above, the primary difference between the two densities appears to be their means. This difference equals


$$
    \begin{aligned}
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]-𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}] & =3.05-2.81 \cr
    & =0.24 . \qquad (2.1)
    \end{aligned}
$$

*[Figure 2.2: image not reproduced; see manuscript p. 15.]*

(a) Women and Men    (b) By Gender and Race
Figure 2.2: Log Wage Density by Gender and Race

A difference in expected log wages of 0.24 is often interpreted as an average 24\% difference between the wages of men and women, which is quite substantial. (For a more complete explanation see Section 2.4.)

**Note.** Section 2.3 Conditional Expectation. Source passage: Ch_02/Ch_02.md, lines 74-104; manuscript p. 14-15.
