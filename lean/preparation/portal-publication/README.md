# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Klausen’s spectrum conjecture for a lattice Lindbladian with non-normal jumps

## Original statement

    For every real coupling $G>0$, let $\mathcal L$ be the full Lindblad generator and $T$ its no-jump part for the model specified below. Both act on the complex Hilbert–Schmidt space $\mathrm{HS}(\ell^2(\mathbb Z))$ of a single particle on the infinite line. Prove that their complex spectra satisfy
    $$
    \sigma(\mathcal L)=\sigma(T)=\operatorname{conv}_{\mathbb R}\{-8G,-4i,0,4i\}.
    $$
    The convex hull is taken in the complex plane as a real vector space.

## Source or original work

    Frederik Ravn Klausen, Spectra of generators of Markovian evolution in the thermodynamic limit: From non-Hermitian to full evolution via tridiagonal Laurent matrices, arXiv:2206.09879v3 (29 September 2025), DOI 10.48550/arXiv.2206.09879. Section Five, subsection Two, Conjecture Five dot Five, page eleven. The conjecture asks whether the quantum jumps leave the spectrum of the specified infinite lattice model unchanged.

## Definitions and assumptions

    Let $(\delta_k)_{k\in\mathbb Z}$ be the position basis, with $S\delta_k=\delta_{k+1}$. Use the Hamiltonian $H=-\widetilde{\Delta}=-(S+S^*)$ and the jump operators
    $$
    L_k=(|\delta_k\rangle+|\delta_{k+1}\rangle)(\langle\delta_k|-\langle\delta_{k+1}|),\qquad k\in\mathbb Z.
    $$
    These are the jump operators at separation one and phase zero. With $I$ the identity on $\ell^2(\mathbb Z)$ and $\rho\in\mathrm{HS}(\ell^2(\mathbb Z))$, set
    $$
    \begin{aligned}
    A&=\sum_{k\in\mathbb Z}L_k^*L_k=4I-2(S+S^*),\\
    T(\rho)&=-i(H\rho-\rho H)-\tfrac G2(A\rho+\rho A),\\
    \mathcal L(\rho)&=T(\rho)+G\sum_{k\in\mathbb Z}L_k\rho L_k^* .
    \end{aligned}
    $$
    Here $\ast$ denotes the adjoint. The series defining $A$ converges in the strong operator topology, and the jump series converges in Hilbert–Schmidt norm. The two spectra are taken in the algebra of bounded complex-linear operators on the stated Hilbert–Schmidt space.
