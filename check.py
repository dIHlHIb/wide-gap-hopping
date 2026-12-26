"""Finite checks for the note, using only the Python 3.8+ standard library."""

from collections import Counter
from itertools import product
from math import isqrt

from walks import exercise, original


def numbers():
    # Work in millionths. For nonnegative R, upper(R) is strictly above
    # 10^6 sqrt(R/S). The bounds are largest at S, even though S is even.
    S, unit = 512**2, 10**6

    def upper(R):
        return 1 + isqrt((R * unit**2) // S)

    def excess(b):
        return 1 + (3 * unit) // S + upper(4*b) + upper(2)

    assert S > 4*36
    assert excess(72) < 37000
    assert (unit - 37000 - 950000) * S > 144 * unit
    assert 36*(100-95+100) <= 38*100
    assert excess(38) < 27000
    assert (83000-54000)*36*S > unit*(S+76*36)
    assert (unit-166000-833000)*S > 77*unit
    # (819/1000 - 1/S)^2 > 4(166/1000 + 231/S)
    assert 819*S > 1000
    assert (819*S-1000)**2 > 4000*S*(166*S+231000)
    # Also check looser rational cutoffs.
    for b, v, w, e in [(72,34000,2800,37000),(38,24100,2770,27000)]:
        assert v*v*S > 4*b*unit**2 and w*w*S > 2*unit**2
        assert (e-v-w)*S > 3*unit
    assert 832**2*S > 4000*(166*S+231000)
    assert min(s for s in range(5,100,2) if 2*(10-2)*s > 3*10**2-2*10) == 19
    print("Arithmetic: E/n below %d and %d millionths, D/n < .083,"
          " P/n > .833 and P/n < .819" % (excess(72), excess(38)))


def measure(word, s, k):
    n = s*k
    assert len(word) == n and all(word.count(x) == k for x in range(s))
    gap = min(abs(word[i]-word[i-1]) for i in range(n))-1
    # Bit sets of occurrence positions intersected with cyclic shifts.
    masks = [sum(1 << i for i,a in enumerate(word) if a == color)
             for color in range(s)]
    profile = [sum(bin(mask & ((mask >> t) | (mask << (n-t)))).count("1")
                   for mask in masks) for t in range(1,n)]
    assert profile == profile[::-1] and sum(profile) == n*(k-1)
    return gap, profile


def examples():
    old = [3,0,4,2,4,0,2,3,4,1,3,1,0,2,1]
    wide = [0,2,0,2,0,3,1,5,3,6,4,1,5,2,4,6,1,4,6,3,5]
    # Li, Li, Zeng and Li, arXiv:2506.00945, Theorem 1.
    sharp = [(a*i)%11 for a in (4,5,6) for i in range(11)]
    assert 2*(3-2)*11 > 3*3**2-2*3
    for word, s, e, half in [(old, 5, 0, [0,2,3,3,3,1,3]),
                             (wide, 7, 1, [0,3,3,2,3,1,2,2,2,3]),
                             (sharp, 11, 3, [0,1,0,2,2,1,1,3,2,3,3,3,3,3,3,3])]:
        gap, h = measure(word,s,3)
        assert gap == e and h == half+half[::-1] and max(h) == 3
        print("Example s=%d k=3  gap=%d  H(1..%d)=%s" % (s,e,len(h),h))


def words(s,k):
    """All uniform cyclic words with step >= s//2 and x[0]=0. No lag pruning."""
    stack = [(0,)]
    while stack:
        prefix = stack.pop()
        tail = prefix[-1]
        if len(prefix) == s*k:
            if tail >= s//2:
                yield prefix
            continue
        for options in (range(tail-s//2+1), range(tail+s//2,s)):
            stack.extend(prefix+(b,) for b in options if prefix.count(b) < k)


def tables(s,k,cap):
    """Candidate edge counts with parallel edges. No use of the lift.

    The d low symbols and d high symbols have equal total degree.
    Every edge avoiding the middle symbol runs between the two parts.
    Thus d links to 0 and 2d exactly k times each. After removing d, row i
    of the table represents low i and column j represents high d+j. Entry
    (i,j) can be nonzero only for i <= j.

    Before filling column j<d, the earlier rows have total k left. If u of
    this remains unused, row j must supply k+u. Each end of this edge must
    then have at least u visits with identical neighbors. These endpoints
    differ from those in other columns. Charge 2u against H(2) <= cap.
    """
    d = s//2
    matrix = [[0]*s for _ in range(s)]

    def put(a,b,c):
        matrix[a][b] = matrix[b][a] = c

    put(d,0,k)
    put(d,s-1,k)

    def fill(j,free,returns):
        assert sum(free) == k
        if j == d:
            for i,r in enumerate(free):
                put(i,2*d,r)
            assert all(sum(row) == 2*k for row in matrix)
            yield [row.copy() for row in matrix]
            return
        for use in product(*(range(r+1) for r in free)):
            u = k-sum(use)
            if 2*u <= returns:
                for i,r in enumerate(use):
                    put(i,d+j,r)
                put(j,d+j,k+u)
                yield from fill(j+1, [a-b for a,b in zip(free,use)]+[k-u],
                                returns-2*u)

    yield from fill(1,[k],cap)


def tours(matrix,k,cap):
    """Count rooted words starting at the middle symbol for this table.

    Each visit pairs an incoming and outgoing incidence. At x, if r visits
    are still unpaired and c incidences lead to one neighbor, at least c-r
    more visits must be returns. Recompute this lower bound at each visit.
    Independently book both ordered lags with every previous copy of x,
    twice at the same lag if it is a half-period. These counts only grow.
    """
    s = len(matrix)
    n, d = s*k, s//2
    choices = [[y for y,c in enumerate(row) if c] for row in matrix]
    unpaired = [row.copy() for row in matrix]
    need = [max(0,max(row)-k) for row in matrix]
    left = [k]*s
    occ = [[] for _ in matrix]
    hits = [0]*n
    path = []
    found = 0

    def grow(i,previous,x,budget):
        nonlocal found
        if i == n:
            if x == d and previous == start:
                gap,h = measure(path,s,k)
                assert gap == d-1 and h == hits[1:] and max(h) <= cap
                found += 1
            return
        row = unpaired[x]
        if not left[x] or not row[previous]:
            return
        legal = True
        for j in occ[x]:
            hits[i-j] += 1
            hits[j-i] += 1
            if hits[i-j] > cap:
                legal = False
        if legal:
            path.append(x)
            occ[x].append(i)
            row[previous] -= 1
            left[x] -= 1
            old = need[x]
            for y in choices[x]:
                if not matrix[x][y] or not row[y]:
                    continue
                row[y] -= 1
                need[x] = max(0,max(row)-left[x])
                rem = budget+old-need[x]-(previous == y)
                if rem >= 0:
                    matrix[x][y] -= 1
                    matrix[y][x] -= 1
                    grow(i+1,x,y,rem)
                    matrix[x][y] += 1
                    matrix[y][x] += 1
                row[y] += 1
            need[x] = old
            left[x] += 1
            row[previous] += 1
            occ[x].pop()
            path.pop()
        for j in occ[x]:
            hits[i-j] -= 1
            hits[j-i] -= 1

    # Guess the predecessor at the cut. Traverse that edge only at the end.
    for start in choices[d]:
        grow(0,start,d,cap-sum(need))
    return found


def main():
    if not __debug__:
        raise SystemExit("Run without -O. Checks require assertions.")
    numbers()
    examples()
    direct, relaxed = {}, {}
    for s,k in [(5,2),(5,3),(5,4),(7,2)]:
        maxima = Counter()
        for word in words(s,k):
            e,h = measure(word,s,k)
            assert e == s//2-1
            original(word,s,k,h[1])
            maxima[max(h)] += 1
        assert maxima
        if s == 5 and k > 2:
            assert min(maxima) == k+1
            relaxed[k] = maxima[k+1]
        if (s,k) == (5,3):
            assert maxima == {4:84, 5:252, 6:192, 7:120, 8:60, 9:12, 10:6, 15:2}
            print("s=5 k=3 peak counts", sorted(maxima.items()))
        direct[s,k] = sum(c for a,c in maxima.items() if a <= k)
        print("Direct s=%d k=%d  total=%d  minimum peak=%d  accepted=%d"
              % (s,k,sum(maxima.values()),min(maxima),direct[s,k]))
    # Rotating to d always suffices. With equal symbol counts, the number
    # of words rooted at d equals the number rooted at 0 in each orbit.
    for k,limit in [(2,9),(3,11),(4,13),(5,21),(6,13)]:
        for s in range(5,limit+1,2):
            total = count = 0
            for m in tables(s,k,k):
                total += 1
                count += tours(m,k,k)
            assert total > 0
            if (s,k) in direct:
                assert count == direct[s,k]
            assert count == (2*s if k == 2 else 0)
            print("Tours s=%d k=%d  tables=%d  accepted=%d" % (s,k,total,count))
    # Relax only the peak cap. This must recover *all* directly counted
    # words in the lowest histogram bin even at multiplicities above 2.
    for k in (3,4):
        cap = k+1
        count = sum(tours(m,k,cap) for m in tables(5,k,cap))
        assert count == relaxed[k] > 0
        print("Control s=5 k=%d  cap=%d  accepted=%d" % (k,cap,count))
    exercise()


if __name__ == "__main__":
    main()
