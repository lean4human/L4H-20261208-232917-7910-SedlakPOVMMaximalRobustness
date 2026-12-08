# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sedlák–Reitzner–Chiribella–Ziman conjecture on maximal POVM incompatibility robustness

## Original statement

    For each positive integer $d$, consider all pairs of finite positive operator-valued measurements (POVMs) on $\mathbb C^d$, with arbitrary, independently varying numbers of outcomes. Is the maximum of their incompatibility robustness
    $$
    \frac12\left(1-\frac1{\sqrt d}\right),
    $$
    with equality attained by a pair of rank-one projective measurements associated with two mutually unbiased orthonormal bases?
    
    The claim asks for a universal upper bound by the displayed number and a mutually unbiased pair attaining equality in each dimension.

## Source or original work

    Michal Sedlák, Daniel Reitzner, Giulio Chiribella and Mário Ziman, Incompatible measurements on quantum causal networks, Phys. Rev. A 93, 052323 (2016), doi:10.1103/PhysRevA.93.052323, arXiv:1511.00976v2 (15 March 2017). arXiv:1511.00976v2, Appendix H, p. 20, opening paragraph and Eqs. (H1)–(H4). Definition 13 in §VI.A specifies the robustness.

## Definitions and assumptions

    If $A=(A_a)_{a=1}^m$ and $B=(B_b)_{b=1}^n$, the outcome counts $m,n$ are positive integers. Each family consists of positive semidefinite matrices on $\mathbb C^d$ summing to $I_d$. The robustness $R_{\mathrm m}(A,B)$ is the least $\lambda\in[0,1]$ for which there are separate noise POVMs $E=(E_a)_{a=1}^m$ and $F=(F_b)_{b=1}^n$ and one joint POVM $G=(G_{ab})_{a,b}$ on $\mathbb C^d$ satisfying
    $$
    \sum_b G_{ab}=(1-\lambda)A_a+\lambda E_a,
    \qquad
    \sum_a G_{ab}=(1-\lambda)B_b+\lambda F_b.
    $$
    Lean uses the infimum of feasible weights. For fixed finite outcome sets this is a minimum since feasible weights are the projection of a closed subset of the compact product of the unit interval and the three POVM spaces, and weight $1$ is feasible.
    
    The attaining POVMs have effects $|u_a\rangle\langle u_a|$ and $|v_b\rangle\langle v_b|$ for orthonormal bases $u,v$ with $|\langle u_a,v_b\rangle|^2=1/d$ for every $a,b$. The separate tester conjecture in Appendix H concerns $R_{\mathrm t}$ and canonical POVMs on an input-output Hilbert space.
