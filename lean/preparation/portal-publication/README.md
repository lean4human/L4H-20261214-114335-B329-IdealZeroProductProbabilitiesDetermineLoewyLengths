# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chakraborty–Patra Conjecture 4.11 on Loewy lengths

## Original statement

    **Conjecture 4.11.** Let
    
    $$
    R\cong\prod_{i=1}^{m}R_i,\qquad S\cong\prod_{j=1}^{\ell}S_j,
    $$
    
    be finite principal ideal rings, where each component is a finite chain ring. If
    
    $$
    \zeta_k(R)=\zeta_k(S)
    $$
    
    for every integer $k\ge 2$, then
    
    $$
    m=\ell,
    $$
    
    and, after a permutation of indices, the corresponding chain-ring components have the same Loewy lengths.
    
    The conclusion says there is a bijection $\sigma\colon\{1,\ldots,m\}\to\{1,\ldots,\ell\}$ with $\lambda(R_i)=\lambda(S_{\sigma(i)})$ for every $i$.

## Source or original work

    Sukrit Chakraborty and Sourav Kanti Patra, Ideal Zero-Product Probability in Finite Commutative Rings, arXiv:2608.14618v1 (2026), DOI 10.48550/arXiv.2608.14618. Section 4.3, Conjecture 4.11, printed page and PDF page 13.

## Definitions and assumptions

    The rings are commutative with identity. A principal ideal ring has all its ideals principal. The ideals of a finite chain ring $A$ are totally ordered by inclusion. If $\mathfrak m$ is its unique maximal ideal, its Loewy length is $\lambda(A)=\min\{n\in\mathbb Z_{\ge 1}\mid\mathfrak m^n=(0)\}$. A field has length $1$.
    
    For $k\ge 2$, write $\mathcal I(A)$ for the set of all ideals, including $(0)$ and $A$. The probability is
    
    $$
    \zeta_k(A)=
    \frac{\bigl|\{(I_1,\ldots,I_k)\in\mathcal I(A)^k\mid I_1\cdots I_k=(0)\}\bigr|}
         {|\mathcal I(A)|^k}.
    $$
    
    The tuples are ordered and repetition is allowed. The product in the numerator is ideal multiplication.
    
    The decompositions are given ring isomorphisms and all chain-ring factors are nonzero. If the empty product is allowed, it is the zero ring and its ideal zero-product probability is $1$.
