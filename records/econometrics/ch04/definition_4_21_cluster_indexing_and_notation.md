[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.21 cluster indexing and notation)

**Depends on:** none

**Statement.**
A difficulty with applying the classical regression framework is that student achievement is likely correlated within a given school. Student achievement may be affected by local demographics, individual teachers, and classmates, all of which imply dependence. These concerns, however, do not suggest that achievement will be correlated across schools, so it seems reasonable to model achievement across schools as mutually independent. We call such dependence **clustered**.

In clustering contexts it is convenient to double index the observations as $\left(Y _ {i g}, X _ {i g}\right)$ where $g=1, \ldots, G$ indexes the cluster and $i=1, \ldots, n _ {g}$ indexes the individual within the $g^{t h}$ cluster. The number of observations per cluster $n _ {g}$ may vary across clusters. The number of clusters is $G$. The total number of observations is $n=\sum _ {g=1}^{G} n _ {g}$. In the Kenyan schooling example the number of clusters (schools) in the estimation sample is $G=121$, the number of students per school varies from 19 to 62, and the total number of observations is $n=5795$.

While it is typical to write the observations using the double index notation $\left(Y _ {i g}, X _ {i g}\right)$ it is also useful to use cluster-level notation. Let $𝒀 _ {g}=\left(Y _ {1 g}, \ldots, Y _ {n _ {g} g}\right)^{\prime}$ and $𝑿 _ {g}=\left(X _ {1 g}, \ldots, X _ {n _ {g} g}\right)^{\prime}$ denote the $n _ {g} \times 1$ vector of dependent variables and $n _ {g} \times k$ matrix of regressors for the $g^{t h}$ cluster. A linear regression model can be written by individual as

$$
    Y _ {i g}=X _ {i g}^{\prime} \beta+e _ {i g}
$$

and using cluster notation as

$$
    𝒀 _ {g}=𝑿 _ {g} \beta+𝒆 _ {g} \qquad (4.48)
$$

where $𝒆 _ {g}=\left(e _ {1 g}, \ldots, e _ {n _ {g} g}\right)^{\prime}$ is a $n _ {g} \times 1$ error vector. We can also stack the observations into full sample matrices and write the model as

$$
    𝒀=𝑿 \beta+𝒆 .
$$

**Note (addendum).** Mathematical completion: Formally, $G \ge 1$ is the number of clusters and $n _ {1}, \dots, n _ {G} \ge 1$ are positive integer cluster sizes summing to $n = \sum _ {g=1}^{G} n _ {g}$; stacking $𝒀 _ {g} \in ℝ^{n _ {g}}$, $𝑿 _ {g} \in ℝ^{n _ {g} \times k}$, and $𝒆 _ {g} \in ℝ^{n _ {g}}$ blockwise defines $𝒀 = (𝒀 _ {1}', \dots, 𝒀 _ {G}')' \in ℝ^{n}$, $𝑿 = (𝑿 _ {1}', \dots, 𝑿 _ {G}')' \in ℝ^{n \times k}$, and $𝒆 = (𝒆 _ {1}', \dots, 𝒆 _ {G}')' \in ℝ^{n}$ (`Definition (A.1 partitioned matrix)`).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1366-1386; manuscript p. 125.
