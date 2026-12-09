# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Closed form of $\int_0^1 T_m$, with numerators A164660 and denominators A164661

## Original statement

    Let $T_0=1$, $T_1=x$, $T_{m+1}=2xT_m-T_{m-1}$, $I_m=\int_0^1T_m(x)\,dx=\sum_{j=1}^{m+1}[x^{j-1}]T_m(x)/j\in\mathbb{Q}$, and let $a(m)$, $d(m)$ be the numerator and denominator of $I_m$ in lowest terms (positive denominator). Then $I_0=1$, $I_1=1/2$, and for $m\ge2$: $I_m=-1/(m^2-1)$ if $m$ is even, $I_m=1/(m+1)$ if $m\equiv1 \pmod 4$, $I_m=-1/(m-1)$ if $m\equiv3\pmod 4$. Consequently $a(0)=1$ and, for $m\ge1$, $a(m)=1$ exactly when $m\equiv1\pmod4$ and $a(m)=-1$ otherwise. Also $d(0)=1$, $d(m)=m^2-1$ for even $m\ge2$, $d(m)=m+1$ for $m\equiv1\pmod4$ (including $m=1$), $d(m)=m-1$ for $m\equiv3\pmod4$.

## Source or original work

    Mathesis: b164660-chebfloor, version 1.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23884882-oeis-a164660-final-formula-29-may-2016-chebyshev-numerators-and-floor/blob/7fbd342d35d6cb2aa94871cc138bcc9a54130497/versions/v1/manuscript/note.tex
    Statement location: quote_1: bytes 3636..4189 sha256 ff0130e2e292bddc1c2d07dcafc9ced53635d1820b76906fcad74a7b8b637f13
    Mathesis target: mathesis-papers/10.5281-zenodo.23884882-oeis-a164660-final-formula-29-may-2016-chebyshev-numerators-and-floor/direct-86f91ca38dcf37fd334693a7
    Source SHA-256: 28c5b14de610f483faf71e3e9a843abded3689f347b7c22e577cf68bbb135455
    Target SHA-256: 5f65feb4d978ea63aa075cfe5744c1e6bc7d9a4d2a8e0b6a2f488e1d62af9fed
    Public package SHA-256: b10ef0f72b586355551777a508200479b552ea4f4fb0d6f8fdecd27fa6568a20

## Definitions and assumptions

    definitions: $T_m$ by $T_0=1$, $T_1=x$, $T_{m+1}=2xT_m-T_{m-1}$; $I_m=\int_0^1T_m=\sum_{j=1}^{m+1}[x^{j-1}]T_m/j$; $a(m)=\num(I_m)$, $d(m)=\den(I_m)$ for the reduced fraction with positive denominator.
    
    domains: $m$ a nonnegative integer; $I_m\in\mathbb{Q}$; $a(m)\in\mathbb{Z}$, $d(m)$ a positive integer.
    
    quantifiers: Values at $m=0,1$; for all $m\ge2$ the three-branch formula for $I_m$; for all $m\ge1$ the numerator description; for all $m$ in the respective branches the denominator formula.
    
    assumptions: None beyond the branch conditions ($m\ge2$ for the $I_m$ formula; $m\ge1$ for the numerator dichotomy; $m\ge2$ even, or $m\equiv1,3\pmod 4$ for the denominators).
    
    boundaries: $m=0,1$ handled separately; $m=1$ falls into the $m\equiv1$ branch for $a$ and $d$. $m=0$ is excluded from the even denominator branch.
    
    nonvacuity: Every branch is inhabited: $m=2$ ($I_2=-1/3$), $m=5$ ($I_5=1/6$), $m=3$ ($I_3=-1/2$); $T_7=64x^7-112x^5+56x^3-7x$ gives $I_7=-1/6$ as in the source table.
    
    prerequisites: $T_m(\cos\theta)=\cos(m\theta)$ (DLMF 18.5.1), substitution $x=\cos\theta$, product-to-sum; the equality of the integral with the coefficient sum.
