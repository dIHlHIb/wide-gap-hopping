"""Internal proof checks. Synthetic walks need not satisfy the theorem's hypotheses."""

from collections import Counter
from itertools import accumulate, combinations, product
from random import Random


def original(word, s, k, h2):
    # Use actual signed steps, including the cyclic seam.
    edges = [(word[i-1], b) for i,b in enumerate(word)]
    r = [abs(a-b)-s//2 for a,b in edges]
    z = sum(abs(2*t-1)-1 for t in r)
    q = sum(t > 1 for t in r)
    assert 2*q <= z <= h2
    signs = [(a < b) == (t > 0) for (a,b),t in zip(edges,r)]
    assert sum(x != signs[i-1] for i,x in enumerate(signs)) <= h2+2*q
    for j in range(1,s//2):
        direct = sum({a,b} == {j,j+s//2} for a,b in edges)
        spanning = sum(min(a,b) < j and j+s//2 < max(a,b) for a,b in edges)
        assert direct == k+spanning
    clean = 0
    n = len(word)
    for i in range(n):
        window = [(i+j)%n for j in range(k)]
        if all(r[j] <= 1 for j in window) and len({signs[j] for j in window}) == 1:
            clean += 1
    assert n-clean <= k*q + (k-1)*h2


def synthetic(s,h,runs,cut,rng,seen):
    # Use an even number of alternating runs or one straight period. Complete the
    # first run so the displacement is 0 modulo s. Consecutive original
    # vertices are separated by odd lengths inside one run.
    runs = runs.copy()
    runs[0] += (sum(runs[1::2])-sum(runs[::2])) % s
    steps, kept = [], []
    for i,length in enumerate(runs):
        steps.extend([(-1)**i]*length)
        while length:
            block = rng.choice([b for b in (1,1,1,3,5) if b <= length])
            kept.extend([1]+[0]*(block-1))
            length -= block
    N, n = len(steps), sum(kept)
    if n <= 2*h:
        kept, n = [1]*N, N
    return inspect(s,h,steps,kept,cut,seen)


def inspect(s,h,steps,kept,cut,seen):
    N, n = len(steps), sum(kept)
    z = N-n
    assert n > 2*h
    steps = steps[cut:]+steps[:cut]
    kept = kept[cut:]+kept[:cut]
    Y = [0]+list(accumulate(steps))
    clock = [0]+list(accumulate(kept))
    assert Y[-1] % s == 0

    def height(t):
        return Y[t%N]+(t//N)*Y[-1]

    def time(t):
        return clock[t%N]+(t//N)*n

    def matched(t,u):
        assert t < u < t+N and kept[t%N] and kept[u%N]
        assert (height(t)-height(u)) % s == 0
        v = time(u)-time(t)
        assert 0 < v < n and (u-t-v)%2 == 0
        return time(t)%n, v

    # Compute all lag capacities at the original vertices, without
    # assuming the synthetic walks have uniform frequencies.
    classes = [[] for _ in range(s)]
    for t in range(N):
        if kept[t]:
            classes[height(t)%s].append(time(t))
    available = [0]*n
    for indices in classes:
        for t,u in combinations(indices,2):
            available[u-t] += 1
            available[t-u] += 1
    cap = max(available)

    def capacity(pairs, target):
        usage = Counter(v for _,v in pairs)
        assert all(count <= available[v] for v,count in usage.items())
        mass = sum(abs(v-target) for _,v in pairs)
        assert max(0,len(pairs)-cap)**2 <= 4*cap*mass
        for sign in (-1,1):
            side = [abs(v-target) for _,v in pairs if sign*(v-target) > 0]
            assert len(side)**2 <= 2*cap*sum(side)

    turns = [t for t in range(N) if steps[t] != steps[t-1]]
    boundaries = turns or [0]
    ends = boundaries[1:]+[boundaries[0]+N]
    long = [(t,u) for t,u in zip(boundaries,ends) if u-t > 2*h]
    if not long:
        return 0
    switches, covered, hits = [], set(), set()
    for j,(t,u) in enumerate(long):
        v,w = long[j-1]
        if j == 0:
            v,w = v-N,w-N
        if steps[t] == steps[v%N]:
            continue
        switches.append(t)
        # Break ties by taking the last extremum.
        center = max(range(v,u+1), key=lambda r: (steps[v%N]*height(r),r))
        assert w <= center <= t
        window = range(center-h,center+h+1)
        vertices = {a%N for a in window}
        assert covered.isdisjoint(vertices) and len(vertices) == 2*h+1
        covered.update(vertices)
        chosen = [a for a in window if kept[a%N]]
        before = len(hits)
        for a,b in combinations(chosen,2):
            if height(a) == height(b):
                item = matched(a,b)
                assert item[1] <= 2*h and item[1]%2 == 0 and item not in hits
                hits.add(item)
        assert len(hits)-before >= len(chosen)-h-1
    capacity(hits, 0)
    assert len(hits) <= h*cap
    assert len(hits)+z >= h*len(switches)
    starts = switches or [0]
    m = len(starts)
    assert m == 1 or m%2 == 0
    seen.add(min(4,m))
    if Y[-1]:
        seen.add('drift')
    A, B, Z, first = [], [], [], []
    for t,u in zip(starts,starts[1:]+[starts[0]+N]):
        sign = steps[t] if switches else steps[long[0][0]]
        a = sign*(height(u)-height(t))
        b = sum(steps[r%N] != sign for r in range(t,u))
        A.append(a)
        B.append(b)
        Z.append(u-t-time(u)+time(t))
        assert a == u-t-2*b
        if a <= 0:
            seen.add('empty')
        arrival = {}
        for r in range(t,u):
            if 0 <= sign*(height(r)-height(t)) < a:
                arrival.setdefault(height(r),r)
        assert len(arrival) == max(0,a)
        delay = [r-t-abs(y-height(t)) for y,r in arrival.items()]
        assert [0]+delay+[2*b] == sorted([0]+delay+[2*b])
        first.append(arrival)
    assert sum(Z) == z and sum(A) == n+z-2*sum(B)
    assert sum(B) <= h*(len(turns)-len(switches))
    E = sum(max(0,a-s) for a in A)
    D = sum(abs(a-s) for a in A)
    assert D == 2*E + m*s - n-z+2*sum(B)

    def record(pairs,t,u):
        if kept[t%N] and kept[u%N]:
            point = matched(t,u)
            assert point not in pairs
            pairs.add(point)
        else:
            seen.add('deleted')

    same = set()
    for visits in first:
        for y,t in visits.items():
            for target in (y-s,y+s):
                if target in visits and visits[target] > t:
                    record(same,t,visits[target])
    capacity(same, s)
    assert E-2*z <= len(same) <= E
    assert sum(max(0,v-s) for _,v in same) <= 2*sum(B)*s
    assert sum(max(0,s-v) for _,v in same) <= z*s
    if m < 3:
        return 1
    cross = set()
    for i,visits in enumerate(first):
        j,r = (i+1)%m,(i+2)%m
        # Join on actual heights translated through the cut, independently
        # of the interval-size formula and the change of coordinates.
        shift = N if r < i else 0
        other = {height(t+shift): t+shift for t in first[r].values()}
        both = [(t,other[y]) for y,t in visits.items() if y in other]
        assert len(both) == max(0,min(A[i],A[j])-max(A[j]-A[r],0))
        if len(both) > s:
            seen.add('clipped')
        for t,u in both[:s]:
            if shift and kept[t%N] and kept[u%N]:
                seen.add('wrap')
                if Y[-1]:
                    seen.add('wrap with drift')
            record(cross,t,u)
            if kept[t%N] and kept[u%N]:
                err = abs(time(u)-time(t)-2*s)
                assert err <= 2*abs(A[j]-s)+sum(2*B[l]+Z[l] for l in (i,j,r))
    capacity(cross, 2*s)
    assert len(cross) >= n-2*sum(B)-z-2*D
    assert sum(abs(v-2*s) for _,v in cross) <= s*(2*D+6*sum(B)+3*z)

    return 2


def grid():
    """Four alternating spans of 3..6 steps. Optionally hide two positions
    in each final triple of steps. Add a two-step excursion after span two.
    """
    buckets = [0,0,0]
    for lengths in product((3,4,5,6),repeat=4):
        a,b,c,d = lengths
        if (a+c-b-d)%5:
            continue
        signs = [1]*a+[-1]*(b+1)+[1]*(c+1)+[-1]*d
        for mask in range(16):
            keep = [1]*len(signs)
            for j,t in enumerate((a,a+b,a+b+c+2,len(signs))):
                if (mask >> j)&1:
                    keep[t-2:t] = [0,0]
            for radius in (1,2):
                buckets[inspect(5,radius,signs,keep,1,set())] += 1
    assert buckets == [32,640,992]
    print("Four-span grid by arc count (no long run, 1-2, 3+)", buckets)


def exercise():
    grid()
    # Stress the integer intersection identity even when progress is negative.
    for a,b,c in product(range(-6,14),repeat=3):
        size = sum(0 <= p-a+b < c for p in range(a))
        assert size == max(0,min(a,b)-max(0,b-c))
        capped = min(5,size)
        assert capped >= 5-sum(max(0,5-t) for t in (a,b,c))-max(0,b-5)
    # All bounded lag histograms up to capacity 3 near an integer target.
    for counts in product(range(4),repeat=7):
        mass = sum(abs(i-3)*v for i,v in enumerate(counts))
        assert max(0,sum(counts)-3)**2 <= 12*mass
    rng = Random(15973)
    seen = set()
    trials = 0
    for h in (1,3,36):
        L = 2*h+1
        for _ in range(40):
            for runs in ([4*L], [L,L], [L,1,L,2*h], [L]*4,
                         [L,2*h,1,2*h,L,L,L,L],
                         [L]+[rng.randint(1,2*L) for _ in range(13)]):
                synthetic(rng.choice([5,7,11]),h,runs,rng.randrange(sum(runs)),rng,seen)
                trials += 1
    assert {1,2,4,'wrap with drift','deleted','empty','clipped'} <= seen
    print("Walk checks: 8000 signed triples, 16384 histograms, %d lifted walks" % trials)
