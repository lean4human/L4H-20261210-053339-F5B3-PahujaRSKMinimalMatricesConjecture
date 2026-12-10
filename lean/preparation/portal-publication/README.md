# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pahuja’s Conjecture 1.1 on minimal matrices of fixed RSK shape

## Original statement

    For every partition $\lambda$ with exactly $n$ parts, every minimal matrix $M=(m_{ij})$ of RSK shape $\lambda$ is symmetric and Hankel. In other words, $m_{ij}=m_{ji}$ for all $1\le i,j\le n$, and there exist integers $s_2,\ldots,s_{2n}$ such that $m_{ij}=s_{i+j}$ for all $1\le i,j\le n$.

## Source or original work

    Nimisha Pahuja, “Minimal Inversions in Integer Matrices of Fixed RSK Shape,” arXiv:2602.14931v1 (2026). §1, p. 2, Conjecture 1.1 and the preceding paragraph defining minimality. The conjecture is restated in §4, pp. 8–9.

## Definitions and assumptions

    Let $n$ be a positive integer and let $\lambda=(\lambda_1,\ldots,\lambda_n)$ satisfy $\lambda_1\ge\cdots\ge\lambda_n>0$. Use $n\times n$ matrices with nonnegative integer entries. Form the RSK biword of $M$ by listing each pair $(i,j)$ exactly $m_{ij}$ times in lexicographic order. Starting from the empty tableau, row-insert the second entries $j$ in this order. Row insertion replaces the leftmost entry strictly greater than the inserted value and passes the displaced entry to the next row. If there is no greater entry, append the value to the row. The RSK shape is the list of row lengths of the resulting tableau.
    
    The inversion count is
    $$
    I(M)=\sum_{\substack{1\le i<k\le n\\1\le \ell<j\le n}} m_{ij}m_{k\ell}.
    $$
    A matrix $M$ of RSK shape $\lambda$ is minimal if $I(M)\le I(M')$ for every nonnegative integer $n\times n$ matrix $M'$ of RSK shape $\lambda$.
