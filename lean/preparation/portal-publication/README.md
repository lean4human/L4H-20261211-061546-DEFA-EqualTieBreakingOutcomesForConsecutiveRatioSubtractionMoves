# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bhagat, Kulkarni, Larsson and Murali’s Conjecture Eleven on two-move subtraction games

## Original statement

    Let $S=\{s_2,s_1\}$ be any two-move subtraction set with $s_1>s_2>0$. Suppose there is a positive integer $k$ such that $\frac{s_1}{s_2}=\frac{k+1}{k}$. For every nonnegative integer heap size $h$, the ordered payoff pairs under the friendly and antagonistic conventions in pure subgame-perfect equilibrium coincide.
    $$o_{\mathrm{FvF}}(h)=o_{\mathrm{AvA}}(h).$$

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson, and Divya Murali. Tie-breaking in self interest cumulative subtraction games. arXiv preprint, version two, 2026. Section Four, page ten, Conjecture Eleven. Definition Two is on pages four and five.

## Definitions and assumptions

    Two players alternate moves on a single heap. A legal move removes $s\in S$ with $s\le h$ and adds $s$ to the mover’s personal total. The game stops when no move is legal. The outcome is an ordered pair with the mover’s remaining payoff first and the other player’s second. At a terminal heap this pair is $(0,0)$. Otherwise, if the outcome at the smaller heap $h-s$ is $(a,b)$ in the next mover’s order, the candidate pair for removing $s$ is $(s+b,a)$. The mover maximizes the first coordinate. Among candidates attaining that maximum, the mover maximizes the second coordinate under $\mathrm{FvF}$ and minimizes it under $\mathrm{AvA}$. Both players commit to the same tie-breaking convention throughout the game.
