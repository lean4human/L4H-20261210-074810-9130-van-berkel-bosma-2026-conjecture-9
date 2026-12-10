# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Van Berkel–Bosma Conjecture 9 on preperiods of strict greedy 2-sumfree sequences

## Original statement

    For every pair of positive integers $f,d$, let $S_{f,f+d}=(s_n)_{n\ge 0}$ be the strictly increasing greedy sequence with $s_0=f$ and $s_1=f+d$. For every $n\ge 0$, choose $s_{n+2}$ as the least integer above $s_{n+1}$ that differs from every sum $s_i+s_j$ with $0\le i<j\le n+1$.
    
    Write $d=r+2fh$ with $1\le r\le 2f$ and $h\ge 0$. Let $K_r$ be the formula in Definition 8 evaluated at these parameters, including the corrections in (k) for $f\ge 5$ and the tables for $1\le f\le 4$. For $f=r=2$, the explicit entries for $h=0,1,2$ take precedence over the overlapping general row, as in Example 10.
    
    The conjecture asserts that the first differences $D_n=s_{n+1}-s_n$ are ultimately periodic and that their preperiod equals $K_r$. The preperiod is the least $k\ge 0$ such that a positive integer $p$ satisfies $D_{n+p}=D_n$ for every $n\ge k$.

## Source or original work

    Daan van Berkel and Wieb Bosma, Periodicity Conjectures for All 2-Sumfree Sequences, arXiv:2609.18522v1, 16 September 2026. DOI 10.48550/arXiv.2609.18522. §3, Conjecture 9, p. 10. Definition 8 is on pp. 7–10. §1, pp. 1–2, defines the greedy sequence and the minimal preperiod. Page references use the printed and PDF numbering.

## Definitions and assumptions

    The parameters $f,d$ are positive integers. The second seed is $g=f+d$. The two summands in the greedy rule must have distinct indices.
