[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.8 parameter identification)

**Depends on:** Definition 12.1, Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
A parameter is **identified** if it is a unique function of the probability distribution of the observables. One way to show that a parameter is identified is to write it as an explicit function of population moments. For example, the reduced form coefficient matrices $\Gamma$ and $\lambda$ are identified because they can be written as explicit functions of the moments of the variables $(Y, X, Z)$. That is,

$$
    \begin{aligned}
    \Gamma & =𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {2}^{\prime}\right]  \qquad (12.20)
    \end{aligned}
$$

$$
    \begin{aligned}
    \lambda & =𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {1}\right] . \qquad (12.21)
    \end{aligned}
$$

These are uniquely determined by the probability distribution of ( $Y _ {1}, Y _ {2}, Z$ ) if Definition 12.1 holds, because this includes the requirement that $𝔼\left[Z Z^{\prime}\right]$ is invertible.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_probabilitystatistics :: Definition 11.1`; Koopmans and Reiersøl (1950, Section 2); Matzkin (2007, Section 2)), let $𝒫 = \lbrace P _ {\theta} : \theta \in \Theta\rbrace$ be a family of structural probability models indexed by $\theta \in \Theta$, and let $\Pi(P _ {\theta})$ denote the induced probability distribution of the observable vector $W = (Y _ {1}, Y _ {2}^{\prime}, Z^{\prime})^{\prime}$ on $(ℝ^{1 + k _ {2} + \ell}, ℬ)$. A structural parameter $\psi : \Theta \to \Psi$ is *point-identified* at $\theta _ {0} \in \Theta$ relative to $𝒫$ if for every $\theta \in \Theta$, $\Pi(P _ {\theta}) = \Pi(P _ {\theta _ {0}}) \implies \psi(\theta) = \psi(\theta _ {0})$ (globally point-identified on $\Theta$ if $\psi(\theta) = \Phi(\Pi(P _ {\theta}))$ for a single well-defined map $\Phi$ on $\lbrace\Pi(P _ {\theta}) : \theta \in \Theta\rbrace$). On the class of distributions with $𝔼[Y _ {1}^{2}] \lt \infty$, $𝔼\Vert Y _ {2}\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, and $𝔼[ZZ^{\prime}] \gt 0$, the moment functionals $\Gamma(\Pi) = (\int zz^{\prime}\thinspace d\Pi)^{-1}(\int zy _ {2}^{\prime}\thinspace d\Pi)$ and $\lambda(\Pi) = (\int zz^{\prime}\thinspace d\Pi)^{-1}(\int zy _ {1}\thinspace d\Pi)$ in (12.20)–(12.21) are uniquely determined rational functions of the second moments of $\Pi$.

**Note.** Defines identification of a parameter as being uniquely determined by the joint probability distribution of the observables. Section 12.8 Identification. Source passage: Ch_12/Ch_12.md, lines 398-412; manuscript p. 340.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koopmans, Tjalling C. and Olav Reiersøl (1950): “The identification of structural characteristics,” *The Annals of Mathematical Statistics*, 21, 165-181. · [DOI 10.1214/aoms/1177729837](https://doi.org/10.1214/aoms/1177729837) (3) Matzkin, Rosa L. (2007): “Nonparametric identification,” in James J. Heckman and Edward E. Leamer (editors) *Handbook of Econometrics*, Volume 6B, 5307-5368, North Holland. · [DOI 10.1016/s1573-4412(07)06073-4](https://doi.org/10.1016/s1573-4412%2807%2906073-4)
