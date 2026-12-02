"""Recompute the two odd lanes of the Pro seed table using Python integers."""
from math import comb, isqrt
from pathlib import Path


def initial(v, residue):
    count = (v + 4 - residue) // 4
    triangular = count * (count - 1) // 2
    sums = (count, triangular, count * (count - 1) * (2 * count - 1) // 6, triangular**2)
    # Expand (4k + residue)^j and exclude 1 in the first lane.
    return [sum(comb(j, k) * residue**(j-k) * 4**k * sums[k] for k in range(j+1))
            - int(residue == 1) for j in range(4)]


def check(table):
    rows = [list(map(int, line.split())) for line in table.read_text().splitlines()]
    n = 8_000_000_000
    root = isqrt(n)
    values = [n // i for i in range(1, n // (root+1) + 1)] + list(range(root, 0, -1))
    state = {v: initial(v, 1) + initial(v, 3) for v in values}
    for p in range(3, root+1, 2):
        swap = 4 if p % 4 == 3 else 0
        low = state[p-1]
        if state[p][swap] == low[swap]:
            continue
        square, cube = p*p, p**3
        for v in values:
            if v < square:
                break
            dest, source = state[v], state[v//p]
            for i in (0, 4):
                k = i ^ swap
                dest[i] -= source[k] - low[k]
                dest[i+1] -= p * (source[k+1] - low[k+1])
                dest[i+2] -= square * (source[k+2] - low[k+2])
                dest[i+3] -= cube * (source[k+3] - low[k+3])
    if len(rows) != 74 or len({row[0] for row in rows}) != 74:
        raise ValueError("Expected 74 distinct nodes")
    for v, *expected in rows:
        if state[v] != expected:
            raise ValueError(f"Moment mismatch at {v}")
    print("Verified 74 nodes, 592 moment values.")


if __name__ == "__main__":
    check(Path(__file__).with_name("moments_cubic_8000000000.tsv"))
