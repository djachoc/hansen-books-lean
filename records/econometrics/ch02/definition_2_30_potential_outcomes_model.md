[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.30 potential outcomes model)

**Depends on:** none

**Statement.**
Rubin (1974) developed the **potential outcomes** framework (also known as the **Rubin causal model**) to clarify the issues. Let $Y$ be a scalar outcome (for example, wages) and $D$ be a binary **treatment** (for example, college attendence). The specification of treatment as binary is not essential but simplifies the notation. A flexible model describing the impact of the treatment on the outcome is

$$
    Y=h(D, U) \qquad (2.52)
$$

where $U$ is an ${\ell \times 1}$ unobserved random factor and $h$ is a functional relationship. It is also common to use the simplified notation $Y(0)=h(0, U)$ and $Y(1)=h(1, U)$ for the potential outcomes associated with non-treatment and treatment, respectively. The notation implicitly holds $U$ fixed. The potential outcomes are specific to each individual as they depend on $U$. For example, if $Y$ is an individual's wage, the unobservables $U$ could include characteristics such as the individual's abilities, skills, work ethic, interpersonal connections, and preferences, all of which potentially influence their wage. In our example these factors are summarized by the labels "Jennifer" and "George".

Rubin described the effect as **causal** when we vary $D$ while holding $U$ constant. In our example this means changing an individual's education while holding constant their other attributes.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, assuming $h : \lbrace0, 1\rbrace \times ℝ^{\ell} \to ℝ$ is Borel-measurable and $U : \Omega \to ℝ^{\ell}$ is a random vector, $Y(0) := h(0, U)$ and $Y(1) := h(1, U)$ are measurable random variables; conversely, any measurable Neyman–Rubin potential-outcome pair $(Y(0), Y(1)) : \Omega \to ℝ^{2}$ (Rubin (1974); Tsiatis (2006, Section 13.2)) is canonically represented in the structural form (2.52) by taking $\ell = 2$, $U := (Y(0), Y(1))^{\prime}$, and $h(d, u _ {0}, u _ {1}) := (1 - d)u _ {0} + d u _ {1}$. Writing $Y _ {i} = h(D _ {i}, U _ {i})$ implicitly imposes the Stable Unit Treatment Value Assumption (SUTVA; Rubin (1980)): no cross-unit interference ($Y _ {i}$ depends on $D _ {i}$ alone, not on other units' treatments $D _ {-i}$; cf. Aronow and Samii (2017)) and no hidden versions of treatment.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1656-1664; manuscript p. 49.

**Note (references).** (1) Aronow, P. M. and Samii, C. (2017). "Estimating average causal effects under general interference, with application to a social network experiment." The Annals of Applied Statistics 11(4), 1912-1947. · [DOI 10.1214/16-AOAS1005](https://doi.org/10.1214/16-AOAS1005) (2) Rubin, Donald B. (1974): “Estimating causal effects of treatments in randomized and nonrandomized studies,” *Journal of Educational Psychology*, 66, 688-701. · [DOI 10.1037/h0037350](https://doi.org/10.1037/h0037350) (3) Rubin, Donald B. (1980): “Randomization analysis of experimental data: The Fisher randomization test: Comment,” *Journal of the American Statistical Association*, 75, 591-593. · [DOI 10.2307/2287653](https://doi.org/10.2307/2287653) (4) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7
