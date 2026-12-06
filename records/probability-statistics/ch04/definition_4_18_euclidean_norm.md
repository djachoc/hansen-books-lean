[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.18 Euclidean norm)

**Depends on:** Definition (4.18 column vector notation), Definition (4.18 transpose)

**Statement.**
The **Euclidean norm** is the Euclidean length of the vector $x$, defined as

$$
    \Vert x\Vert=\left(\sum _ {i=1}^{m} \mkern0mu x _ {i}^{2}\right)^{1 / 2}=\left(x^{\prime} x\right)^{1 / 2} .
$$

**Note (addendum).** Mathematical completion: For $x \in ℝ^{m}$, $\Vert x\Vert = (x^{\prime}x)^{1/2} \ge 0$ (`EuclideanSpace` norm in `Mathlib`; Horn and Johnson (2012, Definition 5.1.1), `hansen_2022_econometrics :: Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)`) satisfies $\Vert x\Vert = 0 \iff x = 0$, $\Vert cx\Vert = \vert c\vert\thinspace\Vert x\Vert$ for $c \in ℝ$, and the triangle inequality (`Theorem 4.20`), equipping $ℝ^{m}$ with its canonical real Hilbert-space structure under the inner product $\langle x, y \rangle := x^{\prime}y$.

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1063-1067; manuscript p. 100.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
