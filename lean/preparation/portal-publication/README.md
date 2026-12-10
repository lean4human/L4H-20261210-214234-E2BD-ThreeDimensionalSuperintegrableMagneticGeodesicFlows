# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximally superintegrable magnetic geodesic flows in dimension three

## Original statement

    Construct, in dimension three, maximally superintegrable magnetic geodesic flows with nontrivial magnetic fields, without a scalar potential, and with first integrals polynomial in momenta.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, and Vladimir S. Matveev, Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry, arXiv:2611.39065v1 (2026). §8.1, Problem 48, p. 52 (PDF p. 52).

## Definitions and assumptions

    Let $x=(x_1,x_2,x_3)$ denote local coordinates on the base and $p=(p_1,p_2,p_3)$ the conjugate momenta. Write $(g^{ij}(x))$ for the symmetric, nondegenerate inverse metric and $A=\sum_{i=1}^3 A_i(x)\,dx_i$ for a local magnetic vector potential. The magnetic two-form is $B=dA$, and nontriviality means $B\not\equiv 0$.
    
    The absence of a scalar potential means that, in local canonical coordinates, the Hamiltonian takes the form
    $$
    H(x,p)=\frac12\sum_{i,j=1}^3 g^{ij}(x)\bigl(p_i+A_i(x)\bigr)\bigl(p_j+A_j(x)\bigr)+c,
    \qquad c\in\mathbb R.
    $$
    
    Maximal superintegrability in dimension three requires $2\cdot 3-1=5$ smooth first integrals. Each is polynomial in the momenta, with coefficients that may vary smoothly with $x$. For $k=1,\ldots,5$, require $\{F_k,H\}=0$, where $\{\cdot,\cdot\}$ is the canonical Poisson bracket. The five differentials $dF_1,\ldots,dF_5$ must be linearly independent on a dense open subset of phase space.
