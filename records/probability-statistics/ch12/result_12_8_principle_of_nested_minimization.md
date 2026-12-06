[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Result (12.8 principle of nested minimization)

**Depends on:** Definition (12.8 concentrated criterion)

**Regime.** Deterministic minimization of a criterion in two possibly vector-valued inputs, for any partition of the variables.

**Delivers.** The joint minimizer from minimization of the concentrated criterion and recovery of the inner minimizer.

**Statement.**
Write the criterion $f(x, y)$ as a function of two possibly vector-valued inputs. The **principle of nested minimization** states that the joint solution

$$
    \left(x _ {0}, y _ {0}\right)=\underset{x, y}{\mathop{\mathrm{argmin}}\nolimits} f(x, y)
$$

is identical to the nested solution

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} \min _ {y} f(x, y)  \qquad (12.6)
$$

$$
    y _ {0}=\underset{y}{\mathop{\mathrm{argmin}}\nolimits} f\left(x _ {0}, y\right) .
$$

It is important to recognize that (12.6) is nested minimization, not sequential minimization. Thus the inner minimization in (12.6) over $y$ is for any given $x$.

This result is valid for any partition of the variables. However, it is most useful when the partition is made so that the inner minimization has an algebraic solution. If the inner minimization is algebraic (or more generally is computationally quick to compute) then the potentially difficult multivariate minimization over the pair $(x, y)$ is reduced to minimization over the lower-dimensional $x$.

**Proof.**
To see how this works, take the criterion $f(x, y)$ and imagine holding $x$ fixed and minimizing over $y$. The solution is

$$
    y _ {0}(x)=\underset{y}{\mathop{\mathrm{argmin}}\nolimits} f(x, y) .
$$

Define the concentrated criterion

$$
    f^{\ast}(x)=\min _ {y} f(x, y)=f\left(x, y _ {0}(x)\right) .
$$

It has minimizer

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f^{\ast}(x) . \qquad (12.7)
$$

We can use numerical methods to solve (12.7). Given the solution $x _ {0}$ the solution for $y$ is

$$
    y _ {0}=y _ {0}\left(x _ {0}\right) .
$$

**Note (addendum).** Mathematical completion (complete hypotheses and proof): Let $f : \Omega \to ℝ$ on a nonempty set $\Omega \subseteq 𝒳 \times 𝒴$, with projection $𝒳 _ {\Omega} := \lbrace x \in 𝒳 : 𝒴(x) \ne \emptyset\rbrace$ and sections $𝒴(x) := \lbrace y \in 𝒴 : (x, y) \in \Omega\rbrace$ (reducing to $𝒴(x) = 𝒴$ when $\Omega = 𝒳 \times 𝒴$). While $\inf _ {(x,y) \in \Omega}f(x, y) = \inf _ {x \in 𝒳 _ {\Omega}}\inf _ {y \in 𝒴(x)}f(x, y)$ always holds in $[-\infty, +\infty]$, writing $f^{\ast}(x) = \min _ {y \in 𝒴(x)}f(x, y) = f(x, y _ {0}(x))$ requires the inner minimum to be attained on $𝒴(x)$ (without attainment, $f(x, y) = x^{2}(1 + e^{-y})$ on $ℝ^{2}$ has joint global minimizers $\lbrace0\rbrace \times ℝ$, yet $\mathop{\mathrm{argmin}}\nolimits _ {y \in ℝ}f(x, y) = \emptyset$ for every $x \ne 0$). Defining $f^{\ast}(x) := \inf _ {y \in 𝒴(x)}f(x, y)$ in general, we have the exact set equivalence $(x _ {0}, y _ {0}) \in \mathop{\mathrm{argmin}}\nolimits _ {(x,y) \in \Omega}f(x, y) \iff [x _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {x \in 𝒳 _ {\Omega}}f^{\ast}(x) \text{ and } y _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {y \in 𝒴(x _ {0})}f(x _ {0}, y)]$: ($\Rightarrow$) for all $y \in 𝒴(x _ {0})$, $f(x _ {0}, y _ {0}) \le f(x _ {0}, y)$ gives $y _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {y \in 𝒴(x _ {0})}f(x _ {0}, y)$ and $f^{\ast}(x _ {0}) = f(x _ {0}, y _ {0})$, and for any $x \in 𝒳 _ {\Omega}$ taking $\inf _ {y \in 𝒴(x)}$ over $f(x _ {0}, y _ {0}) \le f(x, y)$ gives $f^{\ast}(x _ {0}) \le f^{\ast}(x)$; ($\Leftarrow$) for every $(x, y) \in \Omega$, $f(x _ {0}, y _ {0}) = f^{\ast}(x _ {0}) \le f^{\ast}(x) \le f(x, y)$. Equivalently, for maximization of $Q = -f$ (as in profile likelihood, `Procedure (10.6 maximum likelihood estimation)`), $\max _ {(\theta _ {1}, \theta _ {2}) \in \Omega}Q(\theta _ {1}, \theta _ {2}) = \max _ {\theta _ {1} \in 𝒳 _ {\Omega}}Q(\theta _ {1}, \widehat{\theta} _ {2}(\theta _ {1}))$ whenever $\widehat{\theta} _ {2}(\theta _ {1}) \in \mathop{\mathrm{argmax}}\nolimits _ {\theta _ {2} \in 𝒴(\theta _ {1})}Q(\theta _ {1}, \theta _ {2})$ (note $\widehat{\theta} _ {2}(\theta _ {1})$ must be a *global* optimizer on $𝒴(\theta _ {1})$, not merely a local stationary point; for separable nonlinear least squares concentrating out linear parameters via OLS, see Golub and Pereyra (1973) and `hansen_2022_econometrics :: Definition (23.3 nested minimization and concentrated criterion)`).

**Note.** The argument begins with “To see how this works,” defines the concentrated criterion, and ends with recovery of the second minimizer. The definition is also indexed separately. Section 12.8 Nested Minimization. Source passage: Ch_12/Ch_12.md, lines 690-708; proof lines 710-732; manuscript p. 267.

**Note (references).** (1) Golub, Gene H. and Victor Pereyra (1973): “The differentiation of pseudo-inverses and nonlinear least squares problems whose variables separate,” *SIAM Journal on Numerical Analysis*, 10, 413-432. · [DOI 10.1137/0710036](https://doi.org/10.1137/0710036) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch12.lean#L216-L248)
