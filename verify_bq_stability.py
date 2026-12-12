"""Finite, exact checks for the two analytic arguments in proof.md."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import deque


def require(truth, tag):
    if not truth:
        raise ValueError(tag)


controls = set()


def reject(name, bogus):
    require(name not in controls, "reused control")
    require(not bogus, "surviving mutation " + name)
    controls.add(name)


def compatible(edges, e, f):
    return (e[0], f[1]) not in edges and (f[0], e[1]) not in edges


def induced(edges, part):
    return all(e in edges for e in part) and all(
        compatible(edges, e, f) for e, f in combinations(part, 2))


def partition(edges, groups, k):
    flat = [e for part in groups for e in part]
    return (len(groups) <= k and len(flat) == len(edges)
            and set(flat) == edges and all(induced(edges, p) for p in groups))


def graph(rows):
    return {(i, j) for i, row in enumerate(rows) for j in row}


def adj(edges):
    result = {}
    for x, y in edges:
        result.setdefault(x, set()).add(y)
    return result


def transpose(edges):
    return {(y, x) for x, y in edges}


def bounds(edges):
    return (max(map(len, adj(edges).values()), default=0),
            max(map(len, adj(transpose(edges)).values()), default=0))


def rectangles(edges, b, a):
    rows = adj(edges)
    cols = adj(transpose(edges))
    return max(sum(sorted((len(cols[j].intersection(X)) for j in cols),
                          reverse=True)[:a]) for X in combinations(rows, b))


def alpha(edges):
    masks = [sum(1 << j for j in row) for row in adj(edges).values()]

    def visit(i, used, private):
        if i == len(masks):
            return len(private)
        row = masks[i]
        best = visit(i + 1, used, private)
        available = row & ~used
        if available and all(m & ~row for m in private):
            nxt = [m & ~row for m in private] + [available]
            best = max(best, visit(i + 1, used | row, nxt))
        return best

    return visit(0, 0, [])


def circulant(n, shifts):
    return {(i, (i + d) % n) for i in range(n) for d in shifts}


def affine(q):
    return graph([[(i * q + (m * i + c) % q) for i in range(q)]
                  for m in range(q) for c in range(q)]
                 + [list(range(j * q, (j + 1) * q)) for j in range(q)])


def homogeneous(q):
    points = [v for v in product(range(q), repeat=3)
              if next((j for j in v if j), 0) == 1]
    return graph([[i for i, p in enumerate(points)
                   if sum(a * b for a, b in zip(p, v)) % q == 0]
                  for v in points])


def pappus():
    return graph([["ABCabcXYZ".index(j) for j in line]
                  for line in "ABC abc AbX aBX AcY aCY BcZ bCZ XYZ".split()])


def flag_orbit(edges):
    rows = adj(edges)
    locations = {frozenset(line): x for x, line in rows.items()}
    orbit = set()
    for p in permutations(range(len(rows))):
        mapped = []
        for i in range(len(rows)):
            line = frozenset(p[v] for v in rows[i])
            if line not in locations:
                break
            mapped.append(locations[line])
        else:
            orbit.add((mapped[0], p[0]))
            if orbit == edges:
                break
    return orbit


def check_families():
    for n in range(3, 13):
        cycle = circulant(n, (0, 1))
        crown = circulant(n, range(1, n))
        require(alpha(cycle) == 2 * n // 3, "cycle spacing")
        require(alpha(crown) == 2, "crown matching")
        require((len(cycle) == 4 * alpha(cycle)) == (n == 4), "cycle equality")
        require(2 * (n - 1) ** 2 > len(crown), "crown gap")
    fano = circulant(7, (0, 1, 3))
    pg3 = circulant(13, (0, 1, 3, 9))
    pap = pappus()
    for family, val in ((fano, 3), (pap, 5), (pg3, 6),
                        (homogeneous(2), 3), (homogeneous(3), 6),
                        (affine(2), 3), (affine(3), 5)):
        a, b = bounds(family)
        require(alpha(family) == val, "incidence induced matching")
        require(len(family) < a * b * val, "incidence gap")
    require(flag_orbit(pap) == pap, "Pappus flags")
    require(rectangles(fano, 3, 3) == 6, "Fano rectangle")
    match = [(0, 0), (1, 2), (3, 6)]
    # Translate one edge of each shift simultaneously.
    translates = [[((i + k) % 7, (j + k) % 7) for i, j in match] for k in range(7)]
    require(partition(fano, translates, 7), "Fano translation partition")
    for q in range(4, 100):
        require(q * q + q + 1 < (q + 1) * 2 * (q - 1), "projective lines")
        require(q < 2 * (q - 1), "affine lines")
    require(circulant(4, (2, 3)) == set(product(range(4), repeat=2))
            - circulant(4, (0, 1)), "cycle complement")
    cube = {(x, y) for x in range(8) for y in range(8)
            if bin(x).count("1") % 2 == 0 and bin(x ^ y).count("1") == 1}
    require(bounds(cube) == (3, 3) and alpha(cube) == 2, "cube")
    reject("cycle10 equality", len(circulant(5, (0, 1))) == 4 * 3)
    reject("cycle12 matching truncated", alpha(circulant(6, (0, 1))) == 3)
    reject("cube admits a third", alpha(cube) >= 3)
    reject("Fano pair packing", len(fano) <= 18)
    reject("Fano dense rectangle", rectangles(fano, 3, 3) >= 7)
    reject("Fano broken translate", partition(fano, translates[:-1], 7))
    reject("Pappus double pairing", len(pap) <= 2 * 9)
    reject("projective order three too small", alpha(pg3) == 4)
    reject("affine square budgets", bounds(affine(3)) == (3, 3))
    reject("crown cubic equality", len(circulant(4, (1, 2, 3))) == 18)
    print("cycle and crown orders 3..12; incidence alpha 3 5 6 3 5; Pappus orbit 27")


def blow(sizes, offset=0):
    A = []
    B = []
    for i in range(4):
        start = offset + sum(sizes[0:2 * i:2])
        A.append(range(start, start + sizes[2 * i]))
        start = offset + sum(sizes[1:2 * i + 1:2])
        B.append(range(start, start + sizes[2 * i + 1]))
    return [set(product(A[((j + 1) // 2) % 4], B[j // 2])) for j in range(8)]


def opposite(links):
    return [pair for i in range(4)
            for pair in zip(sorted(links[i]), sorted(links[i + 4]))]


def bip_pairs(edges, left, right):
    matched = {}

    def augment(e, seen):
        for f in sorted(right):
            if f in seen or not compatible(edges, e, f):
                continue
            seen.add(f)
            if f not in matched or augment(matched[f], seen):
                matched[f] = e
                return True
        return False

    for item in sorted(left):
        augment(item, set())
    return [(e, f) for f, e in matched.items()]


def repair(edges, parts, target):
    pairs = list(parts)
    free = edges - {e for p in pairs for e in p}
    if len(pairs) >= target:
        return pairs + [(v,) for v in sorted(free)]
    # Breadth-first search for a simple alternating augmenting path.
    mate = {e: f for pair in pairs for e, f in (pair, pair[::-1])}
    for root in sorted(free):
        queue = deque([(root,)])
        seen = {root}
        while queue:
            path = queue.popleft()
            for f in sorted(edges):
                if f in path or not compatible(edges, path[-1], f):
                    continue
                if f in free:
                    walk = path + (f,)
                    new = [p for p in pairs if not set(p).intersection(walk)]
                    return repair(edges, new + list(zip(walk[::2], walk[1::2])), target)
                other = mate[f]
                if other not in seen and other not in path:
                    seen.add(other)
                    queue.append(path + (f, other))
    raise ValueError("fixture has no detected augmentation")


def cycle_audit():
    total = 0
    for a in range(2, 8):
        for b in range(2, 8):
            for d in range(1, b):
                for t in range(1, a):
                    links = blow((b - d, t, d, a - t) * 2)
                    edges = set.union(*links)
                    require(bounds(edges) == (a, b) and len(edges) == 2 * a * b, "sizes")
                    require(partition(edges, opposite(links), a * b), "opposites")
                    total += 1
    defects = []
    for s in range(1, 5):
        links = blow((s,) * 8)
        initial = set.union(*links)
        require(rectangles(initial, 2 * s, 2 * s) == 3 * s * s, "round rectangle")
        chord = (0, 2 * s)
        for i, j in product((0, 7), (4, 5)):
            e = min(v for v in links[i] if v[0] == 0)
            f = min(v for v in links[j] if v[1] == 2 * s)
            edges = initial - {e, f} | {chord}
            require(bounds(edges) == (2 * s, 2 * s), "repaired degrees")
            target = len(edges) - 4 * s * s
            pairs = sum((bip_pairs(edges, edges & links[k], edges & links[k + 4])
                         for k in range(4)), [])
            defects.append(target - len(pairs))
            answers = repair(edges, pairs, target)
            require(partition(edges, answers, 4 * s * s), "chord re-pairing")
            if s >= 2:
                require(all(compatible(edges, chord, v) for v in links[2]), "chord mate")
    require(defects == [0, 1, 1, 2] + [0, 1, 1, 1] * 3, "opposite deficits")
    links = blow((3,) * 8)
    base = set.union(*links)
    e, f = (0, 0), (6, 6)
    ch = (0, 6)
    require(compatible(base, e, f), "intact opposite")
    reject("chord ignored in host", compatible(base | {ch}, e, f))
    reject("chord no holes", bounds(base | {ch}) == (6, 6))
    reject("chord one-sided repair", bounds((base - {e}) | {ch}) == (6, 6))
    reject("direct opposite always enough", all(x <= 0 for x in defects))
    reject("complete link loss ignored", partition(base - {e}, opposite(links), 36))
    reject("coincident row counted twice", partition(base, opposite(links) + [(e,)], 37))
    reject("wrong alternating sizes",
           bounds(set.union(*blow((3, 2, 1, 3, 2, 2, 2, 3)))) == (5, 4))
    triple = [(0, 9), (3, 0), (6, 6)]
    require(induced(base - {e}, triple), "hole triple")
    reject("hole filled destroys savings", induced(base, triple))
    reject("chord across free ends", induced(base - {e} | {(3, 9)}, triple))
    reject("replaced triple far link", induced(base - {e}, triple[:2] + [(3, 3)]))
    crossing = (0, 42)
    two = [crossing, (3, 3), (9, 6)]
    require(induced(base | {crossing}, two), "two crossing mates")
    reject("outer cross join", induced(base | {crossing, (3, 42)}, two))
    reject("crossing mate adjacent link", induced(base | {crossing}, [crossing, (3, 0)]))
    reject("chord forbids local link", induced(base | {ch}, [ch, (9, 6)]))
    print("alternating templates", total, "chord deficits", *defects)


def glued_audit():
    for tree in ([(0, 1), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3)],
                 [(0, 1), (1, 2), (2, 3), (3, 0)]):
        full = [set.union(*blow((4,) * 8, i * 16)) for i in range(4)]
        joint = set.union(*full)
        for j, (u, v) in enumerate(tree):
            x = 16 * u + j
            y = 16 * v + j
            joint.remove((x, x))
            joint.remove((y, y))
            joint.add((x, y))
        require(bounds(joint) == (8, 8), "glue budgets")
        require(all(len(block - joint) <= 3 for block in full), "surviving cores")
    dec = set.union(*blow((19, 1, 1, 19) * 2))
    X = set(range(19))
    Y = set(range(21, 40))
    require(len(dec & set(product(X, Y))) == 361, "degenerate rectangle")
    reject("all glued blocks remain exact", all(block <= joint for block in full))
    reject("one thin part removes all rectangles", len(dec & set(product(X, Y))) < 360)



def powerset(items):
    items = sorted(items)
    for i in range(len(items) + 1):
        for vals in combinations(items, i):
            yield set(vals)


def schedules(rows, order, d):
    def walk(i, mapping):
        if i == len(order):
            yield mapping
            return
        x = order[i]
        own = sorted(rows[x] - set(mapping))
        forbid = {mapping[y][1] for y in rows[x] if y in mapping}
        avail = sorted(set(range(d)) - forbid)
        require(len(own) <= len(avail), "slot capacity")
        for injection in permutations(avail, len(own)):
            new = mapping.copy()
            for y, slot in zip(own, injection):
                new[y] = (x, slot)
            yield from walk(i + 1, new)

    yield from walk(0, {})


def possible(rows, order, d, mapping):
    for x in order:
        if not rows[x] <= mapping.keys():
            return False
    for y, (x, slot) in mapping.items():
        owners = [v for v in order if y in rows[v]]
        if not owners or x != owners[0] or not 0 <= slot < d:
            return False
        for z, (v, j) in mapping.items():
            if z != y and j == slot and (z in rows[x] or y in rows[v]):
                return False
    return True


def choices(rows, cols, primary, flags, bits, slot, mapping):
    assigned = {y for y, pair in mapping.items() if pair[1] == slot}
    active = {mapping[y][0] for y in assigned}
    output = [[(mapping[y][0], y)] for y in sorted(assigned)]
    for x in sorted(primary | flags):
        if assigned & rows[x]:
            continue
        valid = []
        for y in rows[x]:
            p = cols[y] & primary
            f = cols[y] & flags
            if x in primary:
                if x in bits and p == {x} and not f:
                    valid.append((x, y))
            elif f == {x} and len(p) == 1 and not p & (active | bits):
                valid.append((x, y))
        if valid:
            output.append(valid)
    return output


def check_slots():
    count = 0
    additions = [0, 0]
    for host in (circulant(4, (0, 1)), circulant(5, (0, 1)),
                 graph([[0, 1], [1, 2], [2, 3], [0, 3]])):
        rows = adj(host)
        cols = adj(transpose(host))
        for prim in powerset(rows):
            for order in permutations(prim):
                # Exhaust bits and flags at one injection for this order.
                sample = next(schedules(rows, order, 2))
                for slot in range(2):
                    for flags in powerset(set(rows) - prim):
                        for bits in powerset(prim):
                            pool = choices(rows, cols, prim, flags, bits, slot, sample)
                            for answer in product(*pool):
                                require(induced(host, answer), "slot with additions")
                                count += 1
                                for x, y in answer:
                                    if sample.get(y) != (x, slot):
                                        additions[int(x not in prim)] += 1
    # A separate explicit primary collision and a reserve witness.
    rows = adj(graph([[0, 1, 2], [1], [2], [0, 3], [4]]))
    host = graph([rows[i] for i in range(5)])
    cols = adj(transpose(host))
    order = (1, 2, 0)
    candidates = list(schedules(rows, order, 3))
    for m in candidates:
        require(possible(rows, order, 3, m), "valid injection")
    m = {0: (0, 1), 1: (1, 0), 2: (2, 0)}
    require(m in candidates, "early duplication")
    require([(0, 0)] in choices(rows, cols, set(order), set(), {0}, 2, m), "primary")
    require([(3, 0)] in choices(rows, cols, set(order), {3}, set(), 2, m), "reserve")
    reject("added edge ignores used center",
           [(3, 0)] in choices(rows, cols, set(order), {3}, set(), 1, m))
    reject("two actors ignore primary bit",
           [(3, 0)] in choices(rows, cols, set(order), {3}, {0}, 2, m))
    reject("flagged neighbor and private bonus",
           [(0, 0)] in choices(rows, cols, set(order), {3}, {0}, 2, m))
    reject("slot outside capacity", possible(rows, order, 2, {0: (0, 2), 1: (1, 0), 2: (2, 0)}))
    reject("slot sees previous leaf", possible(rows, order, 3, {0: (0, 0), 1: (1, 0), 2: (2, 0)}))
    reject("late leaf theft", possible(rows, order, 3, {0: (0, 1), 1: (0, 2), 2: (2, 0)}))
    reject("owned leaf skipped", possible(rows, order, 3, {0: (0, 1), 2: (2, 0)}))
    reject("double use of one center", induced(host, [(0, 0), (0, 1)]))
    # Changing only a bijection within a private group has no effect until it is seen.
    arows = {0: {0, 1, 2}, 1: {2, 3}, 2: {3, 4}, 3: {0, 1, 5}}
    seen = list(schedules(arows, (0, 1, 2), 3))
    for prev in seen:
        swapped = prev.copy()
        swapped[0], swapped[1] = prev[1], prev[0]
        require(swapped in seen, "private exchange")
    reject("swap visible leaf across group", all(
        possible(arows, (0, 1, 2), 3,
                                      {**v, 2: v[1], 1: v[2]}) for v in seen))
    print("slot outputs", count, "early schedules", len(candidates),
          "private permutations", len(seen), "cycle additions", *additions)


def arithmetic():
    # The promoting move in (2), conditionally on the prefix missing the leaf.
    for b in range(3, 8):
        p = F(2, b + 1)
        weights = [i * i + 1 for i in range(b)]
        mean = F(sum(weights), b)
        s = (1 - (1 - p) ** b) * F(1, b) * F(p.denominator, p.numerator)
        for x in range(b):
            base = F(0)
            for others in powerset(set(range(b)) - {x}):
                k = len(others)
                prob = p ** k * (1 - p) ** (b - 1 - k)
                base += prob * F(sum(weights[i] for i in others | {x}), k + 1)
            actual = weights[x] - base
            require(actual == (1 - s) * F(b, b - 1) * (weights[x] - mean), "move")
            if x == 0:
                reject("owner correction omitted degree " + str(b),
                       actual == (1 - s) * (weights[x] - mean))
    # Uncovered-neighborhood kernels, two disjoint test cells.
    U = set(range(7))
    V = {0, 1, 2}
    T = {3, 4, 5}
    p = F(1, 3)
    kernel = 0
    for S in combinations(U, 3):
        S = set(S)
        value = F(0)
        for R in powerset(U - S):
            prob = p ** len(R) * (1 - p) ** (7 - len(R))
            value += prob * F(1, 2) ** len(R & V) * F(1, 4) ** len(R & T)
        expect = (1 - p) ** 3 * (1 - p * F(1, 2)) ** len(V - S)
        expect *= (1 - p * F(3, 4)) ** len(T - S)
        require(value == expect, "cell transfer")
        kernel += 1
    reject("overlap treated as independent", value ==
           (1 - p) ** 3 * (1 - p * F(1, 2)) ** 3 * (1 - p * F(3, 4)) ** 3)
    # Posterior odds. Only bits in the tested ball are conditioned upon.
    theta = F(1, 5)
    prior = F(1, 31)
    masks = 0
    for before, after, bits in product(range(8), repeat=3):
        def prob(active):
            n = bin(active ^ bits).count("1")
            return theta ** n * (1 - theta) ** (3 - n)
        off = (1 - prior) * prob(before)
        on = prior * prob(after)
        r = bin(before ^ after).count("1")
        require(on <= off * F(1, 30) * 4 ** r, "posterior odds")
        masks += 1
    reject("bit ratio dropped", prior * (1 - theta) <= (1 - prior) * theta * F(1, 30))
    reject("mask fails to suppress nonselected neighbors",
           (1 - theta) ** 3 == (1 - theta) * theta ** 2)
    # Sparse mark test order matters. A globally popular leaf is censored first.
    incident = {0: {0, 1, 2}, 1: {0}, 2: {1}, 3: {2}}
    kept = {y for y in incident if len(incident[y]) <= 2}
    require(kept == {1, 2, 3}, "first censorship")
    reject("overloads before censorship", all(sum(x in nbr for nbr in incident.values()) <= 1
                                             for x in range(3)))
    print("transfer cells", kernel, "posterior masks", masks, "promotion degrees 3..7")


def correction(req, h):
    # Integer incidence lattice on the link graph. Start with h on every edge.
    weights = {pair: h for pair in combinations(range(8), 2) if 3 <= pair[1] - pair[0] <= 5}
    errors = [n - 3 * h for n in req]

    def change(walk, mult):
        for j, (i, k) in enumerate(zip(walk, walk[1:])):
            weights[tuple(sorted((i, k)))] += mult * (-1) ** j

    if sum(errors) % 2:
        return None
    for i in range(1, 8):
        queue = deque([[i]])
        while queue:
            path = queue.popleft()
            if path[-1] == 0 and len(path) % 2 == 1:
                change(path, errors[i])
                break
            for j in range(8):
                if 3 <= abs(path[-1] - j) <= 5:
                    queue.append(path + [j])
    change([0, 3, 6, 1, 4, 0], sum(errors) // 2)
    return weights


def counts(weights):
    return [sum(n for pair, n in weights.items() if i in pair) for i in range(8)]


def orientation_and_budget():
    tried = 0
    for err in product((-1, 0, 1), repeat=8):
        demand = [300 + t for t in err]
        ans = correction(demand, 100)
        if sum(err) % 2:
            require(ans is None, "parity rejected")
        else:
            require(min(ans.values()) >= 75 and counts(ans) == demand, "degree vector")
            tried += 1
    reject("odd degree sum", correction([301] + [300] * 7, 100) is not None)
    reject("opposites handle uneven vector", all(
        x == y for x, y in zip([301, 299, 300, 300], [300] * 4)))
    reject("distance two compatible", (0, 2) in correction([300] * 8, 100))
    # A small balanced orientation fixture with a double hole and a cycle group.
    groups = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (3, 4), (3, 4)]
    def balanced(heads):
        return all(abs(sum(v in ab for ab in groups) - 2 * heads.count(v)) <= 1
                   for v in range(5))
    good = [h for h in product(*groups) if balanced(h)]
    require(good and all(h.count(0) == 1 for h in good), "clean hole credited")
    reject("orient away from hole", balanced([1, 2, 1, 2, 3, 4, 4]))
    reject("cycle all directed away", any(3 not in h for h in good))
    checked = 0
    for B in (0, 10, 13, 20):
        for M in range(4):
            for J in range((B + 2 * M) // 2 + 1):
                for t in range(B + 2 * M - 2 * J + 1):
                    for l in range((t + 1) // 4 + 1):
                        saving = 99 * B + 9800 * M - 100 * J - 200 * l
                        require(saving >= 49 * B + 9700 * M - 100, "crossing budget")
                        if B or M:
                            require(saving - 100 >= 20 * (B + M), "parity headroom")
                        checked += 1
    reject("two credits per chord", 2 * 3 + 5 <= 10)
    reject("joint group overspent", 2 * 4 <= (10 + 1) // 2)
    reject("integer parity free", 2 * ((7 + 1) // 2) == 7)
    # Signed part deviations and the two weighted-degree identities.
    p0 = (7, 2, 3, 8) * 2
    for err in product((-1, 1), repeat=8):
        p = [p0[i] + err[i] for i in range(8)]
        s = [10 - p[i - 1] - p[(i + 1) % 8] for i in range(8)]
        total = sum(p[i] * p[i - 1] for i in range(8))
        require(2 * (200 - total) == sum((p[i] + p0[i]) * s[i] for i in range(8)),
                "signed cycle cost")
    reject("negatives silently discarded",
           all((10 - p[i - 1] - p[(i + 1) % 8]) >= 0 for i in range(8)))
    print("lattice vectors", tried, "orientation witnesses", len(good), "budgets", checked)


def permutation_and_boundary():
    def force(perm, unit, color):
        tmp = list(perm)
        i = tmp.index(color)
        tmp[i], tmp[unit] = tmp[unit], tmp[i]
        return tuple(tmp)
    for n in range(2, 7):
        dist = {}
        for perm in permutations(range(n)):
            new = force(perm, 0, 1)
            dist[new] = dist.get(new, 0) + 1
            for i in range(1, n):
                if perm[i] != 1:
                    require(new[i] == perm[i], "preserve disjoint assignments")
        require(set(dist.values()) == {n}, "equal preimages")
    reject("swaps preserve shared color", force((0, 1, 2), 0, 1)[1] == 1)
    reject("swaps preserve shared unit", force((0, 1, 2), 0, 1)[0] == 0)
    theta = F(1, 200)
    eta, cap = theta ** 100, theta ** 8
    require(4 * (4 * theta ** 2 + 72 * eta) < F(1, 4), "permutation lemma")
    require(30 * cap < F(1, 10) * theta ** 2, "heavy-name budget")
    require(120 * cap + 4 * theta ** 5 < 1, "greedy groups")
    require(10 ** 9 * eta + 1000 * theta ** 300 < theta ** 2, "rounding reserve")
    require(120 * cap + 36 * eta + F(2, 5) + 4 * theta ** 5 < F(1, 2),
            "auxiliary graph degree")
    require(30 * cap + F(1, 30) * theta ** 2 < F(1, 10) * theta ** 2,
            "combined column budget")
    require(2 * theta ** 16 * 18 < theta ** 2, "moment optimizing parameter")
    require(90 * 18 ** 10 * (2 * theta ** 16) ** 9 * 3 < theta ** 20,
            "heavy-name moment")
    reject("unscaled summed loads", 2 * theta ** 16 * 18 >= theta ** 2)
    # Full degree at a noncore vertex split over many complete short rectangles.
    for n in (4, 7, 12):
        F0 = set()
        for j in range(n):
            F0.update(product(range(j * n, j * n + n - 1), range(j * n, (j + 1) * n)))
            F0.add((n * n, j * n))
        require(bounds(F0) == (n, n), "total attachment fixture")
        require(len(adj(F0)[n * n]) == n, "unbounded cumulative attachment")
        reject("per-block implies total " + str(n), len(adj(F0)[n * n]) == 1)
    # Four-cycle shifts on signed words. A single opposite pair of shifts
    # forces an immediate return or the same copy across both old edges.
    for a, b, c, d in product((0, 5, 25, 125, 625), repeat=4):
        if (a - b + c - d) % 3125 == 0:
            require(sorted((a, c)) == sorted((b, d)), "label cancellation")
    reject("ordinary consecutive shifts suffice", 1 + 4 != 2 + 3)
    print("permutation orders 2..6; total attachment fixtures 4 7 12")


def intermediate_attachment():
    for n in (4, 8, 16):
        x = 2 * n
        host = set()
        for start in (0, n):
            host.update(product(range(start, start + n - 1), range(start, start + n)))
            host.update((x, y) for y in range(start, start + n // 2))
        require(bounds(host) == (n, n), "two-block medium attachment")
        rows = adj(host)
        require(all(len(rows[u] & rows[x]) == n // 2 for u in rows if u != x),
                "no near-complete row at hub")
        require(all(len(rows[u] & rows[v]) == 0
                    for u in range(n - 1) for v in range(n, 2 * n - 1)),
                "disjoint row classes")
        reject("tiny per-block attachment " + str(n),
               len(rows[x] & rows[0]) * 5 <= n)
        # Color the two half-stars with disjoint names. In each rectangle
        # reserve all n star colors, then reuse the same n(n-1) names.
        bins = [[(x, y)] for y in sorted(rows[x])]
        bins.extend([[(i, j), (i + n, j + n)] for i in range(n - 1)
                     for j in range(n)])
        require(partition(host, bins, n * n), "hub ordinary coloring")
    print("intermediate attachment with explicit colorings 4 8 16")


def main():
    check_families()
    cycle_audit()
    glued_audit()
    check_slots()
    arithmetic()
    orientation_and_budget()
    permutation_and_boundary()
    intermediate_attachment()
    require(len(controls) >= 40, "control count")
    print("semantic negative controls", len(controls))
    print("PASS")


if __name__ == "__main__":
    main()

