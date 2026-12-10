# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are free products of representable q-matroids representable?

## Original statement

    For every finite field $F=\mathbb{F}_q$ and every ordered pair of representable $q$-matroids $M_i=(E_i,\rho_i)$ over $F$, is the free product $M_1\mathbin{\square}M_2$ representable?
    
    In Definition 2.8, for each subspace $X\le E_1\oplus E_2$, write $X_1=\pi_1(X\cap(E_1\oplus 0))$ and $X_2=\pi_2(X)$, where $\pi_i$ is the projection onto $E_i$. The independent subspaces of $M_1\mathbin{\square}M_2$ are exactly the subspaces $X$ satisfying both
    $$
    \rho_1(X_1)=\dim_F X_1
    \qquad\text{and}\qquad
    \dim_F X_2-\rho_2(X_2)\le \rho_1(E_1)-\rho_1(X_1).
    $$
    These independent subspaces determine the rank function of the free product.

## Source or original work

    Andrew Fulcher, A cyclic flat embedding theorem for transversal q-matroids, arXiv:2603.13550v1 (13 March 2026), DOI 10.48550/arXiv.2603.13550. §1, p. 1 (printed and PDF), in the paragraph on representability under direct sums and free products. The common base field convention and Definition 2.8 are in §2, p. 3.

## Definitions and assumptions

    The spaces $E_1$ and $E_2$ are arbitrary finite-dimensional vector spaces over the same finite field $F$. A $q$-matroid rank function $\rho$ assigns a nonnegative integer to each subspace of its ambient space $E$. For all subspaces $U,V\le E$, it satisfies
    $$
    \rho(U)\le\dim_F U,\qquad
    U\le V\ \Longrightarrow\ \rho(U)\le\rho(V),\qquad
    \rho(U+V)+\rho(U\cap V)\le\rho(U)+\rho(V).
    $$
    
    To define representability, choose coordinates $E\cong F^n$. For each $U\le E$, let the rows of $S_U$ form an $F$-basis of $U$ in these coordinates. The $q$-matroid is representable if there exist a finite extension $K/F$, a nonnegative integer $r$, and a matrix $G\in K^{r\times n}$ satisfying
    $$
    \rho(U)=\operatorname{rank}_K(GS_U^{\mathsf T})
    \qquad\text{for every }U\le E,
    $$
    with the entries of $S_U$ viewed in $K$. Each of the two factors and the free product has its own choice of extension and matrix.
