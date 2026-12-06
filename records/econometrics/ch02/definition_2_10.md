[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition 2.10

**Depends on:** none

**Statement.**
**Definition 2.10** A parameter $\theta \in ℝ$ is identified on $ℱ$ if for all $F \in ℱ$, there is a uniquely determined value of $\theta$.

**Note (addendum).** Mathematical completion: In structural econometrics (`hansen_2022_probabilitystatistics :: Definition 4.23`; Koopmans and Reiersol (1950); Lewbel (2019)), let $𝒮$ be the space of admissible underlying data-generating structures $s$ (e.g., latent uncensored distributions in `Example (2.32 top-coded income)` or potential-outcome laws in Section 2.30), let $M : 𝒮 \to ℱ := M(𝒮)$ map each structure $s$ to the observable data distribution $F = M(s)$, and let $\tau : 𝒮 \to \Theta$ map $s$ to the parameter of interest $\theta = \tau(s)$ (where $\Theta$ may be $ℝ$, $ℝ^{k}$, or a function space such as $L^{1}(ℙ _ {X})$ in `Theorem 2.14`). Point-identification of $\theta$ on $𝒮$ means $M(s _ {1}) = M(s _ {2}) \implies \tau(s _ {1}) = \tau(s _ {2})$ for all $s _ {1}, s _ {2} \in 𝒮$, which holds if and only if there exists a well-defined single-valued functional $g : ℱ \to \Theta$ satisfying $\theta = g(F)$ whenever $F = M(s)$.

**Note.** Here F is the distribution of the observed data and the script F denotes the collection of such distributions. Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1858-1858; manuscript p. 55.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koopmans, Tjalling C. and Olav Reiersøl (1950): “The identification of structural characteristics,” *The Annals of Mathematical Statistics*, 21, 165-181. · [DOI 10.1214/aoms/1177729837](https://doi.org/10.1214/aoms/1177729837) (3) Lewbel, Arthur (2019): “The identification zoo: Meanings of identification in econometrics,” *Journal of Economic Literature*, 57, 835-903. · [DOI 10.1257/jel.20181361](https://doi.org/10.1257/jel.20181361)
