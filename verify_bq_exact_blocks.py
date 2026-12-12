"""Offline finite checks for the boundary and cycle arguments. Python 3."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter, deque
from math import comb, isqrt


controls = set()


def check(ok, label):
    if not ok:
        raise ValueError(label)


def reject(name, mutated_claim):
    check(name not in controls, "duplicate negative control")
    check(not mutated_claim, name)
    controls.add(name)


def edge(u, v):
    check(u * v < 0, "bipartition")
    return (u, v) if u > 0 else (v, u)


def complete(rows, columns):
    return {edge(u, v) for u in rows for v in columns}


def conflict(host, e, f):
    x, y = e
    u, v = f
    return x == u or y == v or (x, v) in host or (u, y) in host


def induced(host, rows):
    return all(e in host for e in rows) and all(
        not conflict(host, e, f) for e, f in combinations(rows, 2))


def valid(host, col, palette=None, lists=None, full=True):
    if full and set(col) != host:
        return False
    parts = {}
    for r, c in col.items():
        if r not in host or (palette is not None and c not in palette):
            return False
        if lists is not None and c not in lists[r]:
            return False
        parts.setdefault(c, []).append(r)
    return all(induced(host, p) for p in parts.values())


def bounded(host, a, b):
    deg = Counter(v for e in host for v in e)
    return all(x > 0 > y and deg[x] <= a and deg[y] <= b for x, y in host)


def residual(host, rows, col, names):
    return {e: set(names) - {c for f, c in col.items() if conflict(host, e, f)}
            for e in rows}


def hall(lists):
    owners = {}

    def insert(e, used):
        for c in sorted(lists[e]):
            if c in used:
                continue
            used.add(c)
            if c not in owners or insert(owners[c], used):
                owners[c] = e
                return True
        return False

    for e in sorted(lists, key=lambda k: (len(lists[k]), k)):
        if not insert(e, set()):
            return None
    return {e: c for c, e in owners.items()}


def list_pairs(host, lists, groups):
    rows = [e for g in groups for e in g]
    check(len(set(rows)) == len(rows) == len(lists) and set(rows) == set(lists),
          "partition")
    check(all(0 < len(g) <= 2 and induced(host, g) for g in groups), "pair joins")
    check(len(groups) <= min(map(len, lists.values())), "pair list sizes")
    used, col, skipped = set(), {}, []
    for g in groups:
        if len(g) == 1:
            continue
        x, y = g
        joint = (lists[x] & lists[y]) - used
        if joint:
            c = min(joint)
            used.add(c)
            col[x] = col[y] = c
        else:
            skipped.append(g)
    left = {e: opts - used for e, opts in lists.items() if e not in col}
    for x, y in skipped:
        check(not left[x] & left[y] and len(left[x] | left[y]) >= len(left),
              "disjoint union")
    last = hall(left)
    check(last is not None, "pair Hall")
    col.update(last)
    check(valid(host, col, lists=lists, full=False), "list choice")
    return col, len(used), len(skipped)


def hubs(n, two):
    p = n * n
    boxes = [complete(range(i*n+1, i*n+n), range(-i*n-n, -i*n))
             for i in range(2)]
    stars = []
    for j in range(1 + two):
        stars.append({(2*n+1+j, -i*n-k-1) for i in range(2)
                      for k in range(j*n//2, (j+1)*n//2)})
    host = set.union(*boxes, *stars)
    check(bounded(host, n, n), "hub degrees")
    names = set(range(p))
    col = {e: i for i, e in enumerate(sorted(set.union(*stars)))}
    check(valid(host, col, names, full=False), "partial hubs")
    for box in boxes:
        ext = residual(host, box, col, names)
        take = hall(ext)
        check(take is not None, "hub completion")
        col.update(take)
    check(valid(host, col, names), "two rectangles")
    if n == 8 and not two:
        r = sorted(e for e in stars[0] if e[1] >= -n)
        reject("hub_half_is_light", len(r)*4 <= n)
        reject("hub_crossings_pair", induced(host, r[:2]))
        reject("missing_star_join", not conflict(host, r[0], min(boxes[0])))
    if n == 8 and two:
        e, f = [min(t for t in s if t[1] >= -n) for s in stars]
        check(induced(host, [e, f]), "crossing pair exists")
        reject("paired_hubs_leave_other_box", any(
            induced(host, [e, f, r]) for r in boxes[1]))
        reject("two_split_hubs_have_union_gap",
               len({r[1] for s in stars for r in s if r[1] < -n}) < n)
    return len(host)


def freeze(a, b):
    p = a*b
    box = complete(range(1, b-2), range(-a, 0))
    w = [b, b+1, b+2]
    cross = {(x, -1) for x in w}
    outer = complete([b]+list(range(2*b, 3*b-1)), range(-2*a+1, -a))
    twigs = [[(x, -a*(3+i)-k) for k in range(1, a)]
             for i, x in enumerate(w[1:])]
    host = box | cross | outer | set(twigs[0]+twigs[1])
    check(bounded(host, a, b) and len(outer) == (a-1)*b, "frozen degrees")
    colors = set(range(p))
    old = {e: i for i, e in enumerate(sorted(outer))}
    old.update({e: (len(outer)+i) % p for i, e in enumerate(twigs[0]+twigs[1])})
    check(valid(host, old, colors, full=False), "frozen valid")
    row = (b, -1)
    seen = [e for e in old if conflict(host, row, e)]
    check(len(seen) == b*(a-1)+2*(a-1), "frozen identity")
    check(len(residual(host, [row], old, colors)[row]) == max(0, b-2*(a-1)),
          "sharp crossing residual")
    if b == 2*a-2:
        reject("equality_one_free", bool(residual(host, [row], old, colors)[row]))
        reject("frozen_bad_improper", not valid(host, old, colors, full=False))
        removed = host - {(w[1], -1)}
        reject("erase_join_no_change", conflict(removed, row, twigs[0][0]))
        reject("count_only_one_twig", b*(a-1)+a-1 >= p)
    if b == 2*a-1:
        reject("above_equality_still_full", len({old[e] for e in seen}) == p)
    for group in twigs:
        for j, e in enumerate(group):
            old[e] = j
    old.update({e: p-b+i for i, e in enumerate(sorted(cross))})
    take = hall(residual(host, box, old, colors))
    check(take is not None, "unfrozen allocation")
    old.update(take)
    check(valid(host, old, colors), "unfrozen full")
    return len(seen)


def split(n):
    half = (n-1)//2
    box = complete(range(1, n), range(-n+1, 0))
    outside = {}
    extra = []
    for j in range(2):
        z, w = -n-j, n+j
        for k in range(n):
            v = 1+j*half+k if k < half else (j+3)*n+k
            outside[v, z] = k
            outside[w, -v] = n+k
        extra.append(((j+3)*n+n-1, z))
    host = box | set(outside)
    colors = set(range(n*n))
    check(bounded(host, n, n) and valid(host, outside, colors, full=False),
          "split coloring")
    lists = residual(host, box, outside, colors)
    check(all(len(li) == len(box)-1 for li in lists.values()) and
          len(set.union(*lists.values())) == len(box)-1, "deficiency one")
    check(hall(lists) is None, "aligned Hall")
    if n == 7:
        reject("aligned_complete", hall(lists) is not None)
        reject("ignore_opposite_side", set.union(*lists.values()) == colors-set(range(n)))
        reject("opposite_crossings_no_host", not conflict(host, (1, -n), (n, -1)))
    for fresh in (2*n, n):
        changed = dict(outside)
        changed[extra[0]] = fresh
        check(valid(host, changed, colors, full=False), "misalignment")
        got = hall(residual(host, box, changed, colors))
        check(got is not None, "deficiency repaired")
        changed.update(got)
        check(valid(host, changed, colors), "actual split colors")
    common = {e: (n if c == 0 else c) for e, c in outside.items()}
    if n == 7:
        reject("shared_crossing_unchecked", valid(host, common, colors, full=False))
    # Make only the last two exterior names on opposite shores coincide.
    common = {e: (2*n-1 if c == n-1 else c) for e, c in outside.items()}
    check(valid(host, common, colors, full=False), "shared outside color")
    take = hall(residual(host, box, common, colors))
    check(take is not None, "common color restores")
    common.update(take)
    check(valid(host, common, colors), "common extension")
    return len(box)


def trap_checks():
    counts = [hubs(n, two) for n in (4, 6, 8, 12) for two in (0, 1)]
    costs = [freeze(a, b) for a, b in ((6, 6), (8, 8), (11, 6), (6, 10), (6, 11))]
    defects = [split(n) for n in (5, 7, 9)]
    print("boundary fixtures", len(counts), sum(counts), costs, defects)



def partner_matching(rows, host):
    """Alternating forest with blossom contraction. Check all output joins."""
    rows = sorted(rows)
    n = len(rows)
    adj = [[j for j, y in enumerate(rows) if not conflict(host, x, y)]
           for x in rows]
    mate = [-1]*n

    def augment(root):
        base = list(range(n))
        pred = [-1]*n
        seen = {root}
        todo = deque([root])

        def ancestor(u, v):
            path = set()
            while True:
                u = base[u]
                path.add(u)
                if mate[u] == -1:
                    break
                u = pred[mate[u]]
            while base[v] not in path:
                v = pred[mate[base[v]]]
            return base[v]

        def mark(x, child, stop, petals):
            while base[x] != stop:
                petals.update((base[x], base[mate[x]]))
                pred[x] = child
                child = mate[x]
                x = pred[child]

        while todo:
            i = todo.popleft()
            for j in adj[i]:
                if base[i] == base[j] or mate[i] == j:
                    continue
                if j == root or (mate[j] >= 0 and pred[mate[j]] >= 0):
                    lca = ancestor(i, j)
                    petals = set()
                    mark(i, j, lca, petals)
                    mark(j, i, lca, petals)
                    for k in range(n):
                        if base[k] in petals:
                            base[k] = lca
                            if k not in seen:
                                seen.add(k)
                                todo.append(k)
                elif pred[j] == -1:
                    pred[j] = i
                    if mate[j] == -1:
                        while j >= 0:
                            x = pred[j]
                            other = mate[x]
                            mate[j], mate[x] = x, j
                            j = other
                        return
                    seen.add(mate[j])
                    todo.append(mate[j])
    for i in range(n):
        if mate[i] < 0:
            augment(i)
    pairs = [[rows[i], rows[j]] for i, j in enumerate(mate) if j > i]
    lone = [[rows[i]] for i in range(n) if mate[i] < 0]
    check(all(induced(host, q) for q in pairs) and len(pairs)*2+len(lone) == n,
          "partner verification")
    return pairs+lone


def cycle(size):
    parts = [[(size*i+j+1)*(1-2*(i % 2)) for j in range(size)]
             for i in range(8)]
    links = [complete(parts[i], parts[(i+1) % 8]) for i in range(8)]
    return parts, links, set.union(*links)


def chord_fixtures():
    sums = [0, 0]
    cases = 0
    for n in (2, 3, 4):
        parts, links, plain = cycle(n)
        p = 4*n*n
        chord = edge(parts[0][0], parts[5][0])
        gaps = []
        for i, j in product((0, 7), (4, 5)):
            holes = {edge(parts[k][0], parts[(k+1) % 8][0]) for k in (i, j)}
            host = (plain - holes) | {chord}
            check(bounded(host, 2*n, 2*n), "chord degrees")
            opposite = sum(min(len(links[k]-holes), len(links[k+4]-holes))
                           for k in range(4))
            gaps.append(len(plain-holes)//2-opposite)
            groups = partner_matching(host, host)
            check(len(groups) == p, "chord matching recovery")
            for shift in (0, 1, 2):
                lists = {}
                for r, group in enumerate(groups):
                    for pos, row in enumerate(group):
                        offset = (pos*p if shift == 1 and r % 3 == 1
                                  else (r % 5 if shift == 2 else 0))
                        lists[row] = set(range(offset, offset+p))
                col, used, skipped = list_pairs(host, lists, groups)
                check(valid(host, col, lists=lists), "chord lists")
                sums[0] += used
                sums[1] += skipped
                cases += 1
        check(gaps == [0, 1, 1, 1], "opposite deficits")
        if n == 2:
            reject("opposites_for_all_chords", sum(gaps) == 0)
            reject("unfreed_chord_end", bounded(plain | {chord}, 4, 4))
            first = edge(parts[0][0], parts[1][1])
            opposite_row = edge(parts[4][1], parts[5][0])
            check(induced(plain, [first, opposite_row]), "opposite absent join")
            reject("chord_ignored_on_opposites", induced(plain | {chord},
                                                        [first, opposite_row]))
            reject("chord_mate_shares_end", induced(plain | {chord}, [chord, first]))
            reject("distance_two_link_match", induced(plain, [first, min(links[2])]))
            reject("third_link_forbidden", not induced(plain, [first, min(links[3])]))
            reject("cycle_all_rows_distinct", hall({e: set(range(p)) for e in plain})
                   is not None)
    print("chord list colorings", cases, "pair successes and skips", *sums)


def triple_fixtures():
    parts, links, plain = cycle(4)
    p = 36
    holes = {edge(parts[i][j], parts[(i+1) % 8][j])
             for i in range(8) for j in range(4)}
    host = plain-holes
    groups = []
    for i, j in product(range(8), range(4)):
        def row(step, k, h):
            return edge(parts[(i+step) % 8][k % 4], parts[(i+step+1) % 8][h % 4])
        triple = [row(-1, j-1, j), row(1, j, j+2), row(4, j, j+3)]
        check(induced(host, triple), "hole triple")
        groups.append(triple)
    check(bounded(host, 6, 6) and len(host) == 96 and
          {x for t in groups for x in t} == host, "above cutoff")
    reject("pair_partition_above_cutoff", 2*p >= len(host))
    reject("restore_anchor", induced(host | {edge(parts[0][0], parts[1][0])},
                                    groups[0]))
    reject("flank_cross_chord", induced(host | {edge(parts[7][3], parts[2][2])},
                                       groups[0]))
    reject("triple_third_touches_flank", induced(host, groups[0][:2]+[min(links[2])]))
    coloring = {x: c for c, t in enumerate(groups) for x in t}
    check(valid(host, coloring, range(p)), "ordinary triples")
    q = p//2
    a, b, c = [set(range(i*q, (i+1)*q)) for i in range(3)]
    special = [a | b, b | c, c | a]
    check(all(len(li) == p for li in special) and
          all(l & r for l, r in combinations(special, 2)), "two-way overlap")
    reject("pairwise_implies_common", bool(set.intersection(*special)))
    reject("empty_triple_union_stronger", 2*len(set.union(*special)) > 3*p)
    reject("color_pair_shrinks_third", bool((special[0] & special[1]) & special[2]))
    col = dict(coloring)
    lists = {x: set(range(p)) for x in host}
    t = groups[0]
    for x, li in zip(t, special):
        lists[x] = li
    col[t[0]] = col[t[1]] = min(b)
    col[t[2]] = min(c)
    other = sorted(set(range(p)) - {min(b), min(c)})
    for name, triple in zip(other, groups[1:]):
        col.update({x: name for x in triple})
    check(valid(host, col, lists=lists), "three way empty repaired")
    wrong = dict(col)
    wrong[t[2]] = min(b)
    reject("common_triple_invalid_list", valid(host, wrong, lists=lists))
    # Every triple is dispersed. Use fresh external names for its third row.
    for i, triple in enumerate(groups):
        r, s, w = triple
        left, mid, right = [set(range(3*p*i+j*q, 3*p*i+(j+1)*q))
                            for j in range(3)]
        lists[r], lists[s], lists[w] = left | mid, mid | right, right | left
        col[r] = col[s] = min(mid)
        col[w] = min(right)
    check(valid(host, col, lists=lists), "all empty triples repaired")
    # A chord and a hole with more than 2P rows at once.
    chord = edge(parts[0][0], parts[3][0])
    rem = {edge(parts[0][0], parts[1][1]), edge(parts[2][1], parts[3][0])}
    perturbed = (host-rem) | {chord}
    surviving = [t for t in groups if not set(t) & rem and induced(perturbed, t)]
    leftovers = perturbed - {e for t in surviving for e in t}
    leftgroups = partner_matching(leftovers, perturbed)
    check(len(surviving)+len(leftgroups) <= p and bounded(perturbed, 6, 6),
          "chord triple budget")
    names = {e: set(range(p)) for e in perturbed}
    col = {x: i for i, t in enumerate(surviving+leftgroups) for x in t}
    check(valid(perturbed, col, lists=names) and len(perturbed) > 2*p,
          "chord and above cutoff full")
    return len(groups), len(surviving), len(leftgroups)


def tiny_pair_lists():
    host = {(i, -i) for i in range(1, 5)}
    rows = sorted(host)
    groups = [rows[:2], rows[2:]]
    cases, skipped = 0, 0
    for sets in product(combinations(range(4), 2), repeat=4):
        lists = {r: set(t) for r, t in zip(rows, sets)}
        col, _, misses = list_pairs(host, lists, groups)
        check(valid(host, col, lists=lists), "exhaustive pairs")
        skipped += misses
        cases += 1
    reject("arbitrary_pair_common", skipped == 0)
    reject("residual_single_name_for_clique", hall({1: {0}, 2: {0}}) is not None)
    reject("hall_test_only_total",
           hall({1: {0}, 2: {0}, 3: {0, 1, 2}}) is not None)
    reject("parallel_use_of_one_row", induced(host, [rows[0], rows[0]]))
    print("pair list families", cases, "skipped pairs", skipped)



def correction(z):
    adj = {tuple(sorted((i, (i+r) % 8))): 0 for i in range(8) for r in (3, 4)}
    odd = [0, 3, 6, 1, 4, 0]

    def push(path, amount):
        for k, pair in enumerate(zip(path, path[1:])):
            adj[tuple(sorted(pair))] += (-1)**k*amount

    for i in range(1, 8):
        path = [i]
        while path[-1] != 0:
            path.append((path[-1]+3) % 8)
        if len(path) % 2 == 0:
            path.extend(odd[1:])
        check(len(path) <= 13 and len(path) % 2 == 1, "even correcting walk")
        push(path, z[i])
    push(odd, F(sum(z), 2))
    return adj


def incident(vec):
    return [sum(val for e, val in vec.items() if j in e) for j in range(8)]


def cycles_and_links():
    seen = 0
    for a, b in ((4, 4), (6, 16), (25, 12), (15, 31), (52, 5)):
        for x, y in product(range(1, b), range(1, a)):
            parts = [b-x, y, x, a-y]*2
            check(all(parts[i-1]+parts[(i+1) % 8] == (b if i % 2 else a)
                      for i in range(8)), "degree equations")
            links = [parts[i]*parts[(i+1) % 8] for i in range(8)]
            check(sum(links) == 2*a*b and links[:4] == links[4:], "opposite totals")
            seen += 1
    steps = 0
    for z in product((-1, 0, 1), repeat=8):
        adj = correction(z)
        check(incident(adj) == list(z) and max(map(abs, adj.values())) <= 132,
              "signed walk identity")
        if sum(z) % 2 == 0:
            check(all(F(w).denominator == 1 for w in adj.values()), "integral")
            steps += 1
    reject("odd_sum_integral", all(F(x).denominator == 1 for x in
                                    correction([1]+[0]*7).values()))
    reject("opposites_span_even", all(v == w for v, w in
                                      zip([1, 0, 1, 0], [0]*4)))
    reject("distance_three_bipartition_correction",
           sum(([2]+[0]*7)[::2]) == sum(([2]+[0]*7)[1::2]))
    badparts = [3, 2, 1, 3, 2, 2, 2, 3]
    reject("wrong_alternating_sizes", all(badparts[i-1]+badparts[(i+1) % 8] ==
                                           (4 if i % 2 else 5) for i in range(8)))
    # Fractional link demand and selection with a missing color on one link.
    demands = [F(9, 10)]+[F(101, 100)]*7
    pair = {ij: F(1, 3)+v for ij, v in correction([x-1 for x in demands]).items()}
    check(incident(pair) == demands and sum(pair.values()) <= 4 and min(pair.values()) > 0,
          "fractional pair correction")
    reject("extra_mass_everywhere", sum([F(101, 100)]*8) <= 8)
    # Exact small sparse proposal distribution. Reject charging proposals twice.
    prob, exp_hits, exp_y, exp_x = F(0), F(0), F(0), F(0)
    options = [((), F(1, 2)), ((0, 3), F(1, 4)), ((0, 4), F(1, 4))]
    for outcome in product(options, repeat=3):
        wt, counts = F(1), Counter()
        for rows, chance in outcome:
            counts.update(rows)
            wt *= chance
        x = sum(counts.values())
        y = sum(comb(j, 2) for j in counts.values())
        check(len(counts) >= x-y, "collision correction")
        prob += wt
        exp_x += wt*x
        exp_y += wt*y
        exp_hits += wt*len(counts)
    check(prob == 1 and exp_x == 3 and exp_y == F(9, 8) and exp_hits >= exp_x-exp_y,
          "proposal moments")
    reject("proposal_waste_zero", exp_hits >= exp_x)
    print("ideal cycles", seen, "even link vectors", steps, "odd", 3**8-steps)


def budget_identities():
    total = 0
    for a, b in ((9, 12), (7, 16), (18, 5)):
        p = a*b
        for da, db, m in product(range(-2, 3), range(-2, 3), range(4)):
            left, right = b-da, a-db
            u, v = F(da, b), F(db, a)
            pos = left*max(0, db)+right*max(0, da)
            neg = left*max(0, -db)+right*max(0, -da)
            check(pos-neg == (u+v-2*u*v)*p, "signed rectangle")
            check(p-(left*right-m) == (u+v-u*v)*p+m, "rectangle slack")
            check(abs(u*v)*p <= 2*max(abs(u), abs(v))*(pos+neg), "rect product")
            total += 1
    ideal = [F(2, 5), F(3, 7), F(3, 5), F(4, 7)]*2
    for err in product((-1, 0, 1), repeat=8):
        act = [x+F(i, 1000) for x, i in zip(ideal, err)]
        ds = [1-act[i-1]-act[(i+1) % 8] for i in range(8)]
        t = sum(v*act[i-1] for i, v in enumerate(act))
        pos = sum(x*max(0, v) for x, v in zip(act, ds))
        neg = sum(x*max(0, -v) for x, v in zip(act, ds))
        check(2*(2-t) == pos-neg+sum(x*v for x, v in zip(ideal, ds)),
              "signed cycle")
        check(abs(2-t-pos+neg) <= F(1, 400)*(pos+neg), "cycle perturbation")
        total += 1
    reject("cycle_factor_one", 2-8*F(49, 100)**2 ==
           8*(F(49, 100)+F(1, 2))*F(2, 100))
    for h, t, m, j in product(range(10), range(10), range(4), range(5)):
        if h+t >= 100*m:
            check(10*m <= F(4*h, 5)+t, "exception reduction")
        for n in range(15, 18):
            k = (n+1)//2
            if j <= n//2:
                check(2*(k-j) >= n-2*j, "parity after pair")
    reject("triple_replaced_by_pair", 2*(36-24) >= 96-2*24)
    # Signed count after a paired interblock arrival.
    tested = 0
    for m, j, t, l0, r in product(range(4), range(3), range(9), range(3), range(6)):
        if 2*l0+r > t:
            continue
        x, p = 2000-m, 1000
        left = x-300*m-j-2*(t-2*l0)+r
        q = 100*m+j+t-l0
        check(2*p-left-2*q == 2*p-x+100*m-j-2*l0-r, "cycle direct cost")
        tested += 1
    reject("paired_arrivals_free", 2*1000-(2000-2*(2-2))-2*(2-1) == 0)
    print("signed profiles", total, "group accounts", tested)


def boundary_scales():
    rho, e1, small = F(1, 10), F(1, 40), F(9, 100)
    check(small < rho and (small-e1)*(F(1, 2)-e1) > e1, "small part obstruction")
    reject("rho_quarter_tolerance", 1-small >= 1-e1)
    # Optimize the exact 200 by 200 rectangle over leaf distributions.
    # On each leaf allocation use the best center mass by sorted visible degrees.
    best = 0
    for b0 in range(101):
        for b1 in range(101):
            left = 195-b0-b1
            for b2 in range(max(0, left-100), min(100, left)+1):
                v = [b0, b1, b2, left-b2]
                avail = sorted([(v[i-1]+v[i], size)
                                for i, size in enumerate((182, 18, 182, 18))],
                               reverse=True)
                need = 195
                val = 0
                for d, size in avail:
                    used = min(need, size)
                    val += used*d
                    need -= used
                best = max(best, val)
    check(195**2-best >= F(65, 1000)*F(475, 1000)*40000, "direct rectangle audit")
    reject("small_part_extra_edges_help", 195**2-best <= 1000)
    sig = F(1, 100)
    root = F(1, 10**6)
    e = root**2
    cutoff = e*F(1, 4)
    tiny = (cutoff*F(1, 1000))**6
    check(e < (sig*F(1, 1000))**2 and 3*root <= sig*F(1, 100) and
          cutoff+tiny < e and 2*tiny < e and tiny < (cutoff*F(1, 100))**4 and
          3*(cutoff*F(1, 1000))**3 < cutoff, "correct extraction")
    reject("same_scale_trim", 3*root <= e)
    reject("prior_gap_reused_on_smaller_copy", e**3 <= tiny**3)
    # Numerical witnesses for a logically admissible positive gap function t^3.
    for j in range(1, 18):
        eps = F(1, 2**(2*j))
        check(eps**3 < F(1, 2**j), "hypothetical scale chain")
    print("minimum missing at size 195", 195**2-best, "allowed", 1000)



def orders_and_masks():
    # A six-cycle. Put all weight on a rotating subset of its edges.
    adj = [(0, 1), (1, 2), (2, 0)]
    ctr = 0
    for mask in range(1, 64):
        w = {}
        for i, contacts in enumerate(adj):
            for k, j in enumerate(contacts):
                w[i, j] = F((mask >> (2*i+k)) & 1, bin(mask).count("1"))
        ux = [sum(w[i, j] for j in contacts) for i, contacts in enumerate(adj)]
        wy = [sum(w.get((i, j), 0) for i in range(3)) for j in range(3)]
        vy = [sum(ux[i]*F(1, 2) for i in range(3) if j in adj[i])
              for j in range(3)]
        diff = [x-y for x, y in zip(wy, vy)]
        r = sum(map(abs, diff))
        f = [F(z, abs(z)+F(1, 30)) for z in diff]
        lam = (max(0, r-F(1, 10)))*F(1, 32)
        rates = [(1+lam*t)*F(1, 2) for t in f]
        expected = F(0)
        drift = F(0)
        for i, contacts in enumerate(adj):
            total = sum(rates[j] for j in contacts)
            expected += 2*sum(w[i, j]*F(rates[j], total) for j in contacts)
            drift += F(sum(f[j]*(w[i, j]-ux[i]*F(1, 2)) for j in contacts), total)
        check(expected == 1+lam*drift and
              expected >= 1+F(1, 40)*max(0, r-F(1, 10))**2, "bias drift")
        if mask == 1:
            reject("reverse_rates_ignore_skew", expected == 1)
        # Exact stationarity implies invariance at two steps.
        if r == 0:
            xnext = [sum(wy[j] for j in contacts)*F(1, 2) for contacts in adj]
            if ux == xnext:
                check(all(y == F(1, 3) for y in wy), "stationary marginals")
        ctr += 1
    for size in (3, 4, 5):
        space = set(range(size))
        for sc, tc in product(combinations(range(size), 2), repeat=2):
            root, test = set(sc), set(tc)
            for q in (F(0), F(2, 3), F(1)):
                val = F(0)
                for bits in product((0, 1), repeat=size):
                    pref = {v for v in space if bits[v]}
                    if not pref & root:
                        val += F(1, 2**size)*(1-q)**len(pref & test)
                check(val == F(1, 4)*(1-q*F(1, 2))**len(test-root), "prefix cells")
                ctr += 1
    reject("test_counts_root_twice", F(1, 4)*(1-F(1, 2))**2 == F(1, 4))
    # Exact finite slot distributions with repeated slots at the last center.
    graph = {(1, -1), (1, -2), (2, -3), (2, -4),
             (3, -2), (3, -4), (3, -5)}
    first = {1: (-1, -2), 2: (-3, -4)}
    counter = Counter()
    dist = F(0)
    for p1, p2 in product(permutations(range(3), 2), repeat=2):
        used = {**dict(zip(first[1], p1)), **dict(zip(first[2], p2))}
        rest = set(range(3))-{used[-2], used[-4]}
        for c in sorted(rest):
            wt = F(1, 36*len(rest))
            selected = [(i, y) for i in first for y in first[i] if used[y] == 0]
            if c == 0:
                selected.append((3, -5))
            check(induced(graph, selected), "slot conflict")
            for row in selected:
                counter[row] += wt
            dist += wt
    check(dist == 1 and set(counter.values()) == {F(1, 3)}, "slot symmetry")
    reject("earlier_slot_reuse", induced(graph, [(1, -2), (3, -5)]))
    theta = F(1, 7)
    prior = F(1, 17)
    for m in range(1, 6):
        for bits in product((0, 1), repeat=m):
            ones = sum(bits)
            lh0 = theta**ones*(1-theta)**(m-ones)
            lh1 = (1-theta)**ones*theta**(m-ones)
            post = F(prior*lh1, prior*lh1+(1-prior)*lh0)
            check(post <= F(prior, 1-prior)*6**m, "smoothing posterior")
    reject("drop_one_mask_factor", (1-theta)**3 <= 6**2*theta**3)
    reject("one_global_list_split", all(len(set(v) & set(range(4))) >= 1
                                         for v in combinations(range(8), 4)))
    print("owner and cell tests", ctr, "slot support", len(counter))


def partition_sum(q, subset, omit=None):
    opts = [sorted(c for c in q[i] if c != omit) for i in subset]
    out = F(0)
    for colors in product(*opts):
        if len(set(colors)) != len(colors):
            continue
        val = F(1)
        for i, c in zip(subset, colors):
            val *= q[i][c]
        out += val
    return out


def injection_checks():
    tested = 0
    for m in (2, 3, 4):
        q = [{(j+i) % (m+2): F(1, m+1) for j in range(m+1)} for i in range(m)]
        for size in range(m+1):
            for sub in combinations(range(m), size):
                z = partition_sum(q, sub)
                check(z > 0, "positive partition")
                for i in sub:
                    rest = tuple(x for x in sub if x != i)
                    check(z >= F(1, 8)*partition_sum(q, rest), "insertion")
                    for c, weight in q[i].items():
                        check(weight*partition_sum(q, rest, c) <= z*8*weight,
                              "single prescription")
                for c in range(m+2):
                    absent = partition_sum(q, sub, c)
                    occ = sum(q[i].get(c, 0)*partition_sum(q,
                              tuple(x for x in sub if x != i), c) for i in sub)
                    check(z == absent+occ and 17*absent >= z, "column avoidance")
                    tested += 1
    q = [{0: F(1, 2), 1: F(1, 2)}, {0: F(1, 2), 2: F(1, 2)}]
    z = partition_sum(q, (0, 1))
    reject("assume_independent_injection", z == 1)
    reject("forbidden_column_available", partition_sum([{0: F(1)}], [0], 0) > 0)
    reject("occupation_drops_all_marginals", F(1, 2)*partition_sum(q, [1], 1)
           <= F(1, 2)*z)
    # An explicit successful star split with nonidentical lists.
    names = set(range(48))
    lists = {i: names - {2*i, 2*i+1} for i in range(16)}
    for j in range(2):
        local = {i: {c for c in lists[i] if c % 2 == j} for i in lists if i % 2 == j}
        check(all(len(x) == 23 for x in local.values()) and hall(local) is not None,
              "local bins")
        check(max(Counter(c for opts in local.values() for c in opts).values()) <= 8,
              "column bound")
    # For a second star, a name need not be absent with probability one.
    for p1, p2, p3 in product([F(i, 8) for i in range(7)], repeat=3):
        # (1-p) >= (1/4)^(4p) follows on this grid by squaring.
        prob = (1-p1)*(1-p2)*(1-p3)
        check(prob**2 >= F(1, 4)**int(8*(p1+p2+p3)), "unused mass")
    print("weighted injection and avoidance tests", tested)


def load_and_switch():
    checked = 0
    for n in (2, 3, 4, 5):
        weights = [F(i, 10) for i in range(1, n+1)]
        for colors in product(range(3), repeat=n):
            for name in range(3):
                s = [v for v, c in zip(weights, colors) if c == name]
                t = sum(s)
                pairs = sum(x*y for i, x in enumerate(s) for j, y in enumerate(s)
                            if i != j)
                check(pairs == t*t-sum(v*v for v in s) and
                      pairs >= t*(t-max(s, default=0)), "second incidence")
                checked += 1
    r = F(1, 10)
    for w in product((F(0), r, r*2, r*9), repeat=4):
        prev = F(0)
        bad = False
        for x in w:
            bad |= x > r and prev > r
            prev += x
        if not bad:
            check(sum(w)-max(w) <= 3*r, "one exceptional source")
    # Check the reverse switching counts in two restricted permutation spaces.
    allowed = [set(range(5))-{i} for i in range(5)]
    allowed[0].discard(4)
    good = [p for p in permutations(range(5)) if all(c in allowed[i]
                                                      for i, c in enumerate(p))]
    target, color = 0, 1
    images = set()
    for p in good:
        if p[target] != color:
            continue
        count = 0
        for j in range(5):
            q = list(p)
            q[target], q[j] = q[j], q[target]
            q = tuple(q)
            if q not in good:
                continue
            check(q not in images, "switch injectivity")
            images.add(q)
            count += 1
            check(all(i == target or c == color or p[i] == c for i, c in enumerate(q)),
                  "no new nonneighbor")
        check(count >= sum(color in li for li in allowed)-(5-len(allowed[target])),
              "column minus loss")
    reject("every_swap_legal", len(images) == 5*sum(x[0] == 1 for x in good))
    reject("row_density_alone", hall({i: set(range(4)) for i in range(5)}) is not None)
    print("load choices", checked, "restricted bijections", len(good), "images", len(images))



def proportional_round(cols, target):
    x = [target]*len(cols)
    members = sorted(set().union(*cols))
    while any(0 < v < 1 for v in x):
        free = [i for i, v in enumerate(x) if 0 < v < 1]
        matrix = [[F(int(t in cols[i])) for i in free] for t in members
                  if sum(t in cols[i] for i in free) > 3]
        check(len(matrix) < len(free), "strictly fewer active constraints")
        pivots = []
        for j in range(len(free)):
            pos = next((i for i in range(len(pivots), len(matrix)) if matrix[i][j]), None)
            if pos is None:
                continue
            ix = len(pivots)
            matrix[ix], matrix[pos] = matrix[pos], matrix[ix]
            matrix[ix] = [F(z, matrix[ix][j]) for z in matrix[ix]]
            for k in range(len(matrix)):
                if k != ix:
                    matrix[k] = [z - matrix[k][j]*y for z, y in zip(matrix[k], matrix[ix])]
            pivots.append(j)
        vec = [F(0)]*len(free)
        idx = next(j for j in range(len(free)) if j not in pivots)
        vec[idx] = F(1)
        for j, row in zip(pivots, matrix):
            vec[j] = -row[idx]
        delta = min(F(1-x[i] if v > 0 else -x[i], v)
                    for i, v in zip(free, vec) if v)
        for i, v in zip(free, vec):
            x[i] += delta*v
        check(all(0 <= v <= 1 for v in x), "round inside cube")
    check(all(abs(sum(x[i]-target for i, col in enumerate(cols) if t in col)) <= 3
              for t in members), "three column discrepancy")
    return x


def groups_and_hubs():
    cols = [{i % 4, 4+(i*7) % 5, 9+(i*11) % 7} for i in range(32)]
    rounded = [sum(proportional_round(cols, t)) for t in (F(1, 3), F(2, 5), F(4, 5))]
    # All degree-two crossing relations on four inside and four outside vertices.
    tests = 0
    for ns in product(combinations(range(4), 2), repeat=4):
        host = {(u+1, -x-1) for u in range(4) for x in ns[u]}
        compatible = [(r, q) for r, q in combinations(sorted(host), 2)
                      if induced(host, (r, q))]
        if not set.intersection(*map(set, ns)):
            check(bool(compatible), "pair when no universal neighbor")
            tests += 1
        if not compatible:
            check(all(s == ns[0] for s in ns), "equal degree nested sets")
    reject("any_two_exterior_stars_pair",
           induced({(1, -1), (1, -2), (2, -2)}, [(1, -1), (2, -2)]))
    # Orientation by adding a common dummy and traversing each even component.
    def balance(edges):
        v = Counter(x for pair in edges for x in pair)
        allrows = edges+[(x, -1) for x in v if v[x] % 2]
        remain, inc = set(range(len(allrows))), Counter()
        while remain:
            start = allrows[min(remain)][0]
            at = start
            while True:
                idx = next((i for i in sorted(remain) if at in allrows[i]), None)
                if idx is None:
                    break
                remain.remove(idx)
                at = sum(allrows[idx])-at
                if idx < len(edges):
                    inc[at] += 1
            check(at == start, "even traversal")
        return all(abs(2*inc[x]-v[x]) <= 1 for x in v)
    for m in range(1, 6):
        check(balance([(0, 1)]*m+[(1, 2), (0, 3), (3, 2), (2, 4)]),
              "balanced selected endpoints")
    # Opposite nonfull parts are equivalent to the absence of adjacent full parts.
    patterns = []
    for bits in product((0, 1), repeat=4):
        cond = not any(bits[i]*bits[i-1] for i in range(4))
        opp = [i for i in range(2) if bits[i]+bits[i+2] == 0]
        check(cond == bool(opp), "opposite nonfull")
        if cond:
            patterns.append(bits)
            for i in range(4):
                if bits[i-1] or bits[(i+1) % 4]:
                    check(not bits[(i+2) % 4], "fallback mate")
    for x, y in product(patterns, repeat=2):
        available = [v for pair in zip(x, y) for v in pair]
        check(any(all(not available[(i+s) % 8] for s in (0, 1, 4, 5))
                  for i in range(8)), "two shore choices")
    reject("opposite_full_means_unsafe", (1, 0, 1, 0) not in patterns)
    reject("neighbor_full_always_safe", (1, 1, 0, 0) in patterns)
    reject("individual_checks_imply_union",
           tuple(max(a, b) for a, b in zip((1, 0, 0, 0), (0, 1, 0, 0))) in patterns)
    print("base relations", tests, "rounded counts", *rounded, "cycle masks", len(patterns)**2)


def chains():
    count = 0
    for rho in (F(1, 2), F(1, 10), F(1, 1000)):
        for tau in (rho*F(1, 11), rho*F(1, 200)):
            for g in (F(1, 20), F(1, 10**9)):
                s = g*F(1, 10**5)
                lam = s*tau**2*F(1, 10**6)
                r = tau**6*F(1, 10**6)
                k1 = F(1000, g)
                k2 = F(2000*(1+k1)**2, lam*r**2)
                alpha = min(F(1, 10**9)*lam**2*r**2, rho**4*F(1, 10**13), F(1, 10*k2))
                eta = alpha**10
                b = eta.denominator**3
                p = b*b
                check(2*k2*alpha**2 < F(1, 4) and 30*alpha < r*lam*F(1, 2),
                      "load constants")
                check(8*eta*F(1, alpha)*(12+F(2, alpha)) < 1-lam and
                      4*alpha+2*eta < 9*lam, "nonclean holes")
                check((1+eta)*(tau*F(1, 10)+F(alpha+tau*F(1, 10), 1-tau*F(1, 10)))
                      < tau, "conflicting remainder")
                size = (1-eta)*b
                check(tau**2*size*F(1, 400)-1-10*eta*size >=
                      tau**2*size*F(1, 1000) and
                      s*tau**2*size*F(1, 2000)-3 >= 10*lam*size, "base constants")
                check(2*10**5*F(eta, alpha)+alpha+101*eta+12*(3*eta+F(1, b)) < tau,
                      "mate costs")
                check((rho*F(1, 2)-F(2*eta, rho)-2*lam)*(rho-eta)*b > 2,
                      "cycle rounding")
                check(132*(rho**2*p*F(1, 10**6)+2) < rho**2*p*F(1, 100) and
                      10**5*eta*p+1 < rho**2*p*F(1, 10**6), "walk buffer")
                check(F(1, 8)*tau**2*p-1 >= F(1, 9)*tau**2*p and
                      tau**6*F(1, 400)-11*r >= tau**6*F(1, 1000), "opposite protection")
                delta = tau**6*F(1, 1000)
                check(16*(48*eta*p*p+1) < (delta*p)**2, "permutation lemma")
                check(12*(10*alpha+3*eta)+12*alpha**2 < g*F(1, 100) and
                      4*s+g*F(1, 50) < g*F(1, 4), "preliminary surplus")
                for w in (F(b, 3)*r, size, 2*alpha**2*p):
                    level = (lam*w*F(1, 16))//1+1
                    check(F(3*p, level)*F(3*k1*w, r*p)**2 <= F(k2*w, p)
                          and F(27*w, level*r)*F(3*k1*w, r*p) <= F(k2*w, p)
                          and 8*(level-1) <= lam*w*F(1, 2), "load tails")
                count += 1
        u = rho*F(1, 1000)
        e = u**16
        d = e**2*F(1, 8)
        ell = d*u**4*F(1, 100)
        nu = d*ell*F(1, 8)
        rate = nu**2
        defect = nu**10
        check(F(1, 10)-5*F(e, u**6)-2*e > 0 and
              100*defect*3+10*u**6 < F(1, 2), "rare choices")
        check(10*defect+2*e+300*3*defect+100*defect < u**4 and
              110*defect+8*rate < u**4 < rho**2*F(1, 10**6), "pair buffer")
        check(10*defect+16*F(ell, d) < u**4 and 12*defect < (rho**2-u**4)*F(1, 2),
              "mass shifts")
        check((1-100*defect)*(1-defect)+d*ell >= 1+7*nu and
              (2-100*defect)*(1+7*nu) >= 2*(1+6*nu) and
              1000*defect < 7*rate*nu and 6*nu < F(1, 10), "sparse proposals")
        check(1200*3*F(defect, u**5)+u**5+150*defect < rho*F(1, 2),
              "triple exhaustion")
    for c in (F(1, 5), F(1, 10**3)):
        check(F(1-c*F(1, 2), 1-c*F(1, 4)) <= 1-c*F(1, 4), "bin renormalization")
        check(-c*c*F(1, 8)+c**2*F(1, 16) == -c**2*F(1, 16), "positive exponent")
        for cap in (12, 39):
            beta = c*F(1, 2)
            length = 1
            while cap*(1-beta)**(length-1) > F(1, 4):
                length *= 2
            a = 4*length**2*cap
            check(F(length**2*cap, a) <= F(1, 4), "path revisits")
            check(F(a, isqrt(a)) >= isqrt(a), "unbounded ratio bins")
    for x in (F(0), F(1, 100), F(1, 4), F(1)):
        omega = F(1, 20)
        left = max(omega-x, x-omega*F(1, 16))
        check(left > omega*F(1, 4), "crossing order")
    print("parameter chains", count, "plus 3 list scales and two bin margins")



def coupled_hubs():
    scenarios = 0
    for n in (4, 6, 8):
        boxes = [complete(range(1+i*n, n+i*n), range(-n*(i+1), -n*i))
                 for i in (0, 1)]
        crossing = [[[(3*n+j, -(k+1+i*n+j*(n//2))) for k in range(n//2)]
                     for j in (0, 1)] for i in (0, 1)]
        host = set.union(*boxes) | {x for pair in crossing for arm in pair for x in arm}
        check(bounded(host, n, n) and len(host) == 2*n*n, "coupled size")
        for t in product(range(n//2+1), repeat=2):
            col = {}
            for i in range(2):
                for k, row in enumerate(crossing[i][0]):
                    col[row] = i*n+k
                for k, row in enumerate(crossing[i][1]):
                    col[row] = i*n+(k if k < t[i] else n//2+k-t[i])
            check(valid(host, col, range(n*n), full=False), "coupled partial")
            extra = []
            for i, box in enumerate(boxes):
                lists = residual(host, box, col, range(n*n))
                deficiency = len(box)-len(set.union(*lists.values()))
                check(deficiency == t[1-i]-t[i], "exact transfer")
                take = hall(lists)
                check((take is None) == (deficiency > 0), "coupled Hall")
                if take is not None:
                    extra.append(take)
            if t[0] == t[1]:
                for rest in extra:
                    col.update(rest)
                check(valid(host, col, range(n*n)), "equal transfer extension")
            if n == 8 and t == (1, 0):
                reject("one_unbalanced_pair_extends", len(extra) == 2)
                check(len(set(col.values())) <= n*n//4, "small exterior palette witness")
            scenarios += 1
    return scenarios


def synthetic_lists():
    # One palette, one rare exceptional outside name and a precolored pair.
    parts, links, host = cycle(2)
    groups = partner_matching(host, host)
    p = 16
    special, survivor = groups[0]
    core = set(range(p))
    lists = {x: set(core) for x in host}
    lists[special] = set(range(p, 2*p))
    for x in groups[1]:
        lists[x].remove(p-1)
        lists[x].add(p)
    chosen = {special: p}
    taken = (lists[groups[1][0]] & lists[groups[1][1]])-{p}
    for x in groups[1]:
        chosen[x] = min(taken)
    rest = [[survivor]]+groups[2:]
    live = {x: lists[x]-set(chosen.values()) for x in host if x not in chosen}
    col, _, _ = list_pairs(host, live, rest)
    chosen.update(col)
    check(valid(host, chosen, lists=lists), "rare and high loss repair")
    reject("exception_must_use_reference", bool(lists[special] & core))
    reject("loss_charged_at_every_row",
           all(p in lists[x] for group in rest for x in group))
    # A crossing at 0 can have two mates, or only one of the prescribed pair.
    z = -100
    crossing = edge(parts[0][0], z)
    joined = host | {crossing} | {edge(x, z) for x in parts[2]}
    pair = [min(links[2]), min(links[5])]
    check(induced(host | {crossing}, [crossing]+pair), "two crossing mates")
    reject("full_part_second_mate", induced(joined, [crossing]+pair))
    check(induced(joined, [crossing, min(links[3])]), "fallback crossing mate")
    # Compatible choices in a smaller host need not survive a two-sided cut.
    box = complete([1, 2], [-1, -2])
    other = {(3, -1), (1, -3)}
    check(induced(other, other), "removed joins")
    reject("internal_deletion_preserves_crossings", induced(box | other, other))
    # Compress the inside endpoints to a single port, keeping outer endpoints.
    row = [(-1, x) for x in (4, 5, 6)]
    merged = [edge(x, -1) for _, x in row]
    before = [(4, -2), (4, -3), (4, -4)]
    after = [edge(v, -1) for v, _ in before]
    reject("contracted_hub_still_simple", len(set(after)) == len(before))
    check(conflict(set(merged), merged[0], merged[1]), "common port conflict")
    # Split the common inside endpoint without adding any witness between ports.
    split_host = {merged[0], (5, -2)}
    reject("split_crossing_preserves_all_conflicts",
           conflict(split_host, merged[0], (5, -2)))
    # Opposite compatibility can be lost between mates, despite a legal crossing.
    internal = complete([1, 2, 3], [-1, -2, -3])-{(1, -1)}
    bnd = (1, -4)
    mate = (2, -1)
    check(induced(internal | {bnd}, [bnd, mate]), "hole assigned mate")
    reject("outside_join_at_hole_mate", induced(internal | {bnd, (2, -4)}, [bnd, mate]))


def main():
    trap_checks()
    print("coupled pair budgets", coupled_hubs())
    synthetic_lists()
    chord_fixtures()
    print("triple partition and perturbed survivors", *triple_fixtures())
    tiny_pair_lists()
    cycles_and_links()
    budget_identities()
    boundary_scales()
    orders_and_masks()
    injection_checks()
    load_and_switch()
    groups_and_hubs()
    chains()
    check(len(controls) >= 45, "semantic regression count")
    print("named negative controls", len(controls))
    print("PASS")


if __name__ == "__main__":
    main()

