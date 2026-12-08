# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Coefficients of the third compositional iterate of OEIS A396798 modulo 8

## Original statement

    Let \(A(X)\in\mathbb Z[[X]]\) be the series with zero constant term satisfying
    \[
    A=X+A^{\circ 4}A^{\circ 5}.
    \]
    Here \(A^{\circ 0}=X\) and \(A^{\circ(k+1)}=A^{\circ k}\circ A\), where \(F\circ G=F(G(X))\). The product on the right is ordinary multiplication of formal power series.
    
    Prove that the residues modulo \(8\) of \([X^n]A^{\circ 3}\) for \(n>1\) repeat \(3,1,7,5\), starting at \(n=2\). Equivalently, for every natural number \(n\ge 2\),
    \[
    [X^n]A^{\circ 3}\equiv
    \begin{cases}
    3 & (n-2)\bmod 4=0,\\
    1 & (n-2)\bmod 4=1,\\
    7 & (n-2)\bmod 4=2,\\
    5 & (n-2)\bmod 4=3
    \end{cases}
    \pmod 8.
    \]

## Source or original work

    Paul D. Hanna, OEIS A396798 (2026). OEIS A396798, revision 19, third %C conjecture on A^3(x). The opening %F line and %F (1.a) give the series and iteration convention.
    
    > Conjecture: [x^n] A^3(x) == [3,1,7,5] repeating (mod 8) for n > 1.
    
    Dev D. Goyal's October 2026 preprint proves this clause in Corollary 3.2, p. 7.

## Definitions and assumptions

    The coefficient ring is \(\mathbb Z\). Require \([X^0]A=0\) and the displayed equation. The conclusion applies to every natural number \(n\ge 2\).
