# /// script
# requires-python = ">=3.10"
# dependencies = ["networkx>=3.3,<4"]
# ///
"""Check the reduction against distances, independently of all asymptotic arguments.

Run `uv run check_counts.py`. Every numerical comparison is an integer comparison.
"""

from itertools import combinations

import networkx as nx


def imbalances(tree):
    d = dict(nx.all_pairs_shortest_path_length(tree))
    delta = {}
    for u, v in combinations(tree, 2):
        votes = sum((d[w][u] < d[w][v]) - (d[w][v] < d[w][u]) for w in tree)
        delta[u, v] = delta[v, u] = abs(votes)
    return delta


def check_root(tree, delta, root):
    n = len(tree)
    paths = nx.single_source_shortest_path(tree, root)
    size = dict.fromkeys(tree, 1)
    for vertex, path in sorted(paths.items(), key=lambda row: -len(row[1])):
        if vertex != root:
            size[path[-2]] += size[vertex]
    assert all(2 * size[w] <= n for w in tree[root])
    short = dict.fromkeys(tree[root], 0)
    for z, path in paths.items():
        if z == root:
            continue
        b = path[1]
        j = len(path) - 1
        for i, v in enumerate(path[:-1]):
            left, right = path[(i + j + 1) // 2], path[(i + j + 2) // 2]
            value = delta[v, z]
            assert value == n - size[left] - size[right]
            if j - i <= 2:
                short[b] += value**3
            elif i > 0:
                assert value >= max(n - 2 * size[v], i + j - 1)
    for b in tree[root]:
        if size[b] == 1:
            assert short[b] == (n - 2) ** 3
            continue
        light = sum(24 * size[z] <= n for z, path in paths.items() if z != root and path[1] == b)
        assert 8 * short[b] >= 9 * light * (n - 2) ** 3


def double_broom(k, a):
    tree = nx.path_graph(k)
    for i in range(a):
        tree.add_edge(0, k + i)
        tree.add_edge(k - 1, k + a + i)
    return tree


def check_broom(k, a):
    tree = double_broom(k, a)
    delta = imbalances(tree)
    n = len(tree)
    for u, v in combinations(tree, 2):
        if u >= k:
            expected = 0
        elif v < k:
            expected = abs(k - 1 - u - v)
        else:
            j = u + 1 if v < k + a else k - u
            expected = n - 2 if j == 1 else a + k - 2 if j == 2 else k + 1 - j
        assert delta[u, v] == expected, (k, a, u, v)
    for p in (2, 3, 7):
        score = sum(delta[u, v] ** p for u, v in combinations(tree, 2))
        local = 2 * a * ((n - 2) ** p + (a + k - 2) ** p)
        assert (p + 1) * (score - local) <= (2 * a * k + (p + 1) * k * (k - 1) // 2) * k**p
    for root in nx.centroid(tree):
        check_root(tree, delta, root)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    trees = roots = pairs = 0
    for n in range(3, 13):
        for tree in nx.nonisomorphic_trees(n):
            delta = imbalances(tree)
            trees += 1
            pairs += len(delta) // 2
            for root in nx.centroid(tree):
                check_root(tree, delta, root)
                roots += 1
    print(f"Orders 3..12: {trees} unlabelled trees, {pairs} pairs, {roots} centroid choices")
    cases = [(k, a) for k in range(3, 21) for a in range(1, 10)]
    cases += [(14, 72), (15, 72), (32, 48), (33, 48)]
    for k, a in cases:
        check_broom(k, a)
    print(f"{len(cases)} double brooms: distance counts and integer upper bounds passed")
