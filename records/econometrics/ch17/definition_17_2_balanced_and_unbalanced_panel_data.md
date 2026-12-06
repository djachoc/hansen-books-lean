[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.2 balanced and unbalanced panel data)

**Depends on:** Definition (17.1 panel data)

**Statement.**
It is typical to index observations by both the individual $i$ and the time period $t$, thus $Y _ {i t}$ denotes a variable for individual $i$ in period $t$. We index individuals as $i=1, \ldots, N$ and time periods as $t=1, \ldots T$. Thus $N$ is the number of individuals in the panel and $T$ is the number of time series periods.

Panel data sets can involve data at any time series frequency though the typical application involves annual data. The observations in a data set will be indexed by calendar time which for the case of annual observations is the year. For notational convenience it is customary to denote the time periods as $t=$ $1, \ldots, T$, so that $t=1$ is the first time period observed and $T$ is the final time period.

When observations are available on all individuals for the same time periods we say that the panel is **balanced**. In this case there are an equal number $T$ of observations for each individual and the total number of observations is $n=N T$.

When different time periods are available for the individuals in the sample we say that the panel is **unbalanced**. This is the most common type of panel data set. It does not pose a problem for applications but does make the notation cumbersome and also complicates computer programming.

For unbalanced panels the time index $t=1, \ldots, T$ denotes the full set of time periods. For example, in the data set Invest1993 there are observations for the years 1960 through 1991, so the total number of time periods is $T=32$. Each individual is observed for a subset of $T _ {i}$ periods. The set of time periods for individual $i$ is denoted as $S _ {i}$ so that individual-specific sums (over time periods) are written as $\sum _ {t \in S _ {i}}$.

The observed time periods for a given individual are typically contiguous (for example, in Table 17.1, firm \#32 is observed for each year from 1970 through 1977) but in some cases are non-continguous (if, for example, 1973 was missing for firm \#32). The total number of observations in the sample is $n=\sum _ {i=1}^{N} T _ {i}$.

**Note (addendum).** Mathematical completion: For each individual $i \in \lbrace1, \dots, N\rbrace$, the observed period set $S _ {i} \subseteq \lbrace1, \dots, T\rbrace$ is non-empty with cardinality $T _ {i} := \vert S _ {i}\vert \in \lbrace1, \dots, T\rbrace$ (a balanced panel corresponds to $S _ {i} = \lbrace1, \dots, T\rbrace$ and $T _ {i} = T$ for all $i$, giving $n = N T$). Two structural distinctions matter for unbalanced panels: first, transformations that eliminate additive individual effects $u _ {i}$ require $T _ {i} \ge 2$ (Section 17.8 and Section 17.10), since any singleton cluster with $T _ {i} = 1$ is annihilated by within-demeaning and yields zero first differences; second, non-contiguous $S _ {i}$ (internal gaps) leaves the within transformation $\dot{Y} _ {it} = Y _ {it} - T _ {i}^{-1}\sum _ {s \in S _ {i}} Y _ {is}$ well-defined on all $T _ {i}$ observations, whereas first-differencing $\Delta Y _ {it} = Y _ {it} - Y _ {i,t-1}$ (Section 17.10) and lag-dependent dynamic specifications (Section 17.36) are defined only at periods $t \in S _ {i}$ for which the required adjacent lags $\lbrace t - 1, \dots, t - p\rbrace$ also belong to $S _ {i}$.

**Note.** Section 17.2 Time Indexing and Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 25-31, 35-37; manuscript p. 602.
