[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.11 cyclic property of trace)

**Depends on:** Definition (A.11 conformable matrices and matrix product), Definition (A.11 trace)

**Regime.** deterministic; conformable matrices A (k x r) and B (r x k)

**Delivers.** cyclic trace identity tr(AB) = tr(BA)

**Statement.**
A useful property is

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of trace cyclicity): Neither $𝑨$ nor $𝑩$ need be square: it suffices that $𝑨 \in ℝ^{k \times r}$ and $𝑩 \in ℝ^{r \times k}$ ($k, r \ge 1$), so that $𝑨𝑩 \in ℝ^{k \times k}$ and $𝑩𝑨 \in ℝ^{r \times r}$ are square (`Matrix.trace_mul_comm` in `Mathlib`; Horn and Johnson (2012, Section 0.2.4), Magnus and Neudecker (2019, Section 1.7), and companion `hansen_2022_econometrics :: Result (A.5 trace of a matrix product)`). *Proof*: By `Definition (A.11 conformable matrices and matrix product)` and `Definition (A.11 trace)`, $(𝑨𝑩) _ {ii} = \sum _ {j=1}^{r} a _ {ij}b _ {ji}$ ($1 \le i \le k$) and $(𝑩𝑨) _ {jj} = \sum _ {i=1}^{k} b _ {ji}a _ {ij}$ ($1 \le j \le r$); interchanging the two finite sums gives $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = \sum _ {i=1}^{k}\sum _ {j=1}^{r} a _ {ij}b _ {ji} = \sum _ {j=1}^{r}\sum _ {i=1}^{k} b _ {ji}a _ {ij} = \mathop{\mathrm{tr}}\nolimits(𝑩𝑨)$. The trace is also linear ($\mathop{\mathrm{tr}}\nolimits(c𝑿 + d𝒀) = c\mathop{\mathrm{tr}}\nolimits(𝑿) + d\mathop{\mathrm{tr}}\nolimits(𝒀)$ for $𝑿, 𝒀 \in ℝ^{k \times k}$), transpose-invariant ($\mathop{\mathrm{tr}}\nolimits(𝑿^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑿)$; `hansen_2022_econometrics :: Definition (A.5 trace)`), satisfies $\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \sum _ {i=1}^{k}\sum _ {j=1}^{r} a _ {ij}^{2} = \Vert 𝑨\Vert _ {F}^{2}$, and is invariant under cyclic permutations $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪) = \mathop{\mathrm{tr}}\nolimits(𝑨(𝑩𝑪)) = \mathop{\mathrm{tr}}\nolimits((𝑩𝑪)𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑩𝑪𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑪𝑨𝑩)$ for conformable products, whereas non-cyclic permutations fail in general ($𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr], 𝑩 = \bigl[\substack{0\cr 1}\mkern4mu \substack{0\cr 0}\bigr], 𝑪 = \bigl[\substack{1\cr 0}\mkern4mu \substack{0\cr 0}\bigr]$ give $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪) = 1 \ne 0 = \mathop{\mathrm{tr}}\nolimits(𝑨𝑪𝑩){}$).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 446-450; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L33-L39)
