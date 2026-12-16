"""Check the finite witnesses in Seven.pdf. Run with python3 -B check.py.

All arithmetic is exact. (a, b) means a + i*b. No libraries outside Python.
The universal implication is the dimension argument on page 1.
"""
from itertools import combinations, permutations, product
from pathlib import Path


def require(test, why):
    if not test:
        raise ValueError(why)


def load_witnesses():
    lines = [s.strip() for s in Path(__file__).with_name("witnesses.txt")
             .read_text(encoding="utf-8").splitlines()
             if s.strip() and not s.startswith("#")]
    require(len(lines) == 24, "expected three labelled matrices")
    for start, label in zip((0, 8, 16), "MXY"):
        require(lines[start] == label, "unexpected matrix order")
        rows = [list(map(int, s.split())) for s in lines[start+1:start+8]]
        require(all(len(row) == 7 for row in rows), "expected seven columns")
        yield rows


def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def conj(z):
    return z[0], -z[1]


def gram(a, b):
    parts = [mul(conj(z), w) for z, w in zip(a, b)]
    return tuple(map(sum, zip(*parts)))


def quartet(u, q):
    r, s, i, j = q
    return mul(mul(conj(u[r][i]), u[r][j]), mul(u[s][i], conj(u[s][j])))


indices = range(7)
pairs = list(combinations(indices, 2))
support = ("1111000", "1110100", "1111010", "1110101", "1111111", "1111111", "1111111")
squares = {(r, s, i, j) for (r, s), (i, j) in product(pairs, repeat=2)
           if all(support[x][y] == "1" for x in (r, s) for y in (i, j))}
require(len(squares) == 183, "wrong support census")


def hits(u):
    mask = tuple("".join("0" if z == (0, 0) else "1" for z in row) for row in u)
    require(mask == support, "incorrect support")
    require(all(gram(u[r], u[s]) == (0, 0) for r, s in pairs), "rows not orthogonal")
    values = {q: quartet(u, q) for q in squares}
    require((0, 0) not in values.values(), "zero on a supported square")
    return {q for q, (x, y) in values.items() if y == 0 and x < 0}


def relabel(u, flip, core, bottom):
    g, h = (1, 0) if flip else (0, 1)
    rows = (g, h, g+2, h+2) + bottom
    cols = core + (3+g, 3+h, 5+g, 5+h)
    return [[u[r][i] for i in cols] for r in rows]


def group(g):  # g = 0 or 1. All indices here start at zero.
    return ({(g, g+2, i, 3+g) for i in range(3)} |
            {(g+2, c, 3+g, 5+g) for c in range(4, 7)})


def main():
    m, x, y = load_witnesses()
    real = [[(v, 0) for v in row] for row in m]
    a = [list(zip(u, v)) for u, v in zip(x, y)]
    b = relabel(a, True, (0, 1, 2), (4, 5, 6))
    for label, u, expected in (
        ("M", real, [12, 15, 20, 8, 40, 24, 120]),
        ("Z", a, [4, 8, 14, 34, 1375640, 141780, 35445]),
        ("Z swapped", b, [8, 4, 34, 14, 1375640, 141780, 35445]),
    ):
        require([gram(v, v) for v in u] == [(n, 0) for n in expected], "row norms")
        print(label, "negative real quartets out of 183 =", len(hits(u)))

    common = squares.copy()
    count = 0
    for flip, core, bottom in product((False, True), permutations(range(3)),
                                      permutations(range(4, 7))):
        h = hits(relabel(real, flip, core, bottom))
        require(group(0) <= h or group(1) <= h, "expected a whole group")
        common &= h
        count += 1
    require(not common and count == 72, "unexpected common hit")
    print("PASS 72 relabellings of M have no common negative rectangle")

    for u in (a, b):
        values = [quartet(u, q) for q in squares]
        require(sum(y == 0 and x > 0 for x, y in values) == 7, "positive count")
        require(sum(y != 0 for _, y in values) == 170, "nonreal count")
    print("PASS each complex witness has 7 positive real and 170 nonreal quartets")
    left, right = hits(a), hits(b)
    require(left == group(0) and right == group(1) and not left & right, "wrong hit sets")
    # Any guaranteeing pair must pass these two witnesses. The proof shows sufficiency.
    candidates = [q for q in combinations(sorted(squares), 2)
                  if left.intersection(q) and right.intersection(q)]
    require(len(candidates) == 36, "wrong number of pairs")
    print("PASS disjoint groups of six, 36 pairs pass both complex witnesses")


if __name__ == "__main__":
    main()
