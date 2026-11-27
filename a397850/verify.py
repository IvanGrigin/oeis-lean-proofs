"""Check the printed witnesses and count tilings of fixed rectangles independently."""

from collections import defaultdict
from functools import cache
from pathlib import Path
import platform
import re

# Terms for n = 1,...,39 displayed at https://oeis.org/A397850 .
OEIS = (
    0, 0, 3, 0, 0, 13, 0, 0, 73, 0, 8, 437, 2, 112, 2687, 74, 1242,
    16861, 1364, 12178, 107789, 18088, 110432, 702267, 201172, 951812,
    4665849, 2011782, 7929550, 31615313, 18774656, 64537420, 218358547,
    167112026, 516754214, 1535560265, 1438190386, 4090202022, 10977572595,
)


def valid_piece(cells):
    """Recognize intervals or staggered dominoes by their row or column slices."""
    for points in (cells, [(c, r) for r, c in cells]):
        lines = defaultdict(list)
        for r, c in points:
            lines[r].append(c)
        if len(cells) == 3 and len(lines) == 1:
            cols = next(iter(lines.values()))
            if max(cols) - min(cols) == 2:
                return True
        if len(cells) == 4 and len(lines) == 2:
            top, bottom = sorted(lines)
            if bottom - top != 1:
                continue
            upper, lower = lines[top], lines[bottom]
            if all(len(row) == 2 and max(row) - min(row) == 1 for row in (upper, lower)):
                if abs(min(upper) - min(lower)) == 1:
                    return True
    return False


def check_witnesses():
    proof = Path(__file__).with_name("PROOF.md").read_text(encoding="utf-8")
    grids = re.findall(r"^\*\*Width (\d+)\*\*\n\n```text\n([A-Z\n]+?)\n```$", proof, re.M)
    if [int(width) for width, _ in grids] != [11, 13]:
        raise ValueError("Expected the two base diagrams in PROOF.md")
    for width, grid in grids:
        rows = grid.splitlines()
        if len(rows) != 4 or any(len(row) != int(width) for row in rows):
            raise ValueError(f"Invalid dimensions for width {width}")
        pieces = defaultdict(list)
        for r, row in enumerate(rows):
            for c, label in enumerate(row):
                pieces[label].append((r, c))
        for label, cells in pieces.items():
            if not valid_piece(cells):
                raise ValueError(f"Invalid piece {label} in width {width}")
        bars = sum(len(cells) == 3 for cells in pieces.values())
        print(f"4 x {width}: {bars} straight trominoes, {len(pieces)-bars} zigzags; valid")


# Top-to-bottom silhouettes, already including every distinct orientation.
# This counter does not read the witnesses or use valid_piece.
TILES = (("###",), ("#", "#", "#"),
         ("##.", ".##"), (".##", "##."),
         ("#.", "##", ".#"), (".#", "##", "#."))


def count_tilings(width):
    """Memoized exact cover, branching on the first empty cell, column by column."""
    size = 4 * width
    full = (1 << size) - 1
    anchored = [[] for _ in range(size)]
    for tile in TILES:
        for left in range(width - len(tile[0]) + 1):
            for top in range(4 - len(tile) + 1):
                indices = [4 * (left + c) + top + r
                           for r, row in enumerate(tile)
                           for c, mark in enumerate(row) if mark == "#"]
                anchored[min(indices)].append(sum(1 << i for i in indices))

    @cache
    def ways(occupied):
        if occupied == full:
            return 1
        empty = full ^ occupied
        first = (empty & -empty).bit_length() - 1
        return sum(ways(occupied | tile) for tile in anchored[first]
                   if not (occupied & tile))

    total = ways(0)
    ways.cache_clear()
    return total


if __name__ == "__main__":
    print(f"Python {platform.python_version()} | exact integers | height 4")
    check_witnesses()
    print("n  count")
    for n, expected in enumerate(OEIS, start=1):
        actual = count_tilings(n)
        if actual != expected:
            raise ValueError(f"Width {n}: counted {actual}, expected {expected}")
        print(f"{n:2} {actual}")
    print(f"All {len(OEIS)} counts match OEIS A397850.")
