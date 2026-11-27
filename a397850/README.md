# Tiling the 4 × n rectangle for every n ≥ 11

Let $a(n)$ count partitions of the $4\times n$ array of unit cells into straight trominoes and zigzag tetrominoes. A piece may be rotated or reflected, so both S and Z are available. A partition may use just one kind of piece. The cells have fixed positions and the pieces carry no labels. The sequence starts at $n=1$. Javier Alejandro Cabrera Otten records positivity for $n\ge11$ as an empirical observation. [OEIS A397850](https://oeis.org/A397850)

**Theorem.** For every integer $n\ge11$ there is such a tiling.

**Proof.** In each diagram, the cells with the same letter form one piece. A three-cell letter occupies three consecutive cells on a line. A four-cell letter consists of two parallel, adjacent dominoes offset by one cell along their length. These descriptions allow every piece to be checked directly.

**Width 11**

```text
AAABCCCDDEF
GHBBIIDDJEF
GHBKKIIJJEF
GHKKLLLJMMM
```

**Width 13**

```text
AAABBCCCDDDEF
GHBBIIJJKKKEF
GHLLLIIJJMMEF
GHNNNOOOMMPPP
```

A $4\times3$ block is tiled by placing one horizontal tromino in each row. Four such blocks side by side tile width 12. Appending one block along the right edge of any tiled rectangle of height 4 adds three columns. The old and new pieces cover disjoint sets of cells and together fill the enlarged rectangle.

For each $n\ge11$, divide $n-11$ by 3. Its remainder $r\in\{0,1,2\}$ selects the tiled base of width $11+r$, and its quotient is the number of blocks to append. This gives a tiling of width $n$. ∎

The [independent enumeration](verify.py) checks the two diagrams printed here and reproduces the 39 terms displayed in the [OEIS entry](https://oeis.org/A397850). In particular, $a(10)=0$, so 11 is the least threshold for positivity at every subsequent width. [Run log](run.log)

## Lean

[lean/A397850.lean](lean/A397850.lean) proves `A397850.main`: for every n ≥ 11 there is a tiling of the 4 × n rectangle by straight trominoes and S/Z-tetrominoes (a list of placed pieces whose cells lie on the board and cover every cell exactly once). No `sorry`, standard axioms only.
