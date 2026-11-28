"""Verify the 32-vertex example and its cut and orientation certificates."""

from collections import Counter, defaultdict, deque


def vertex(side, block, index):
    return side, block, index


def edge(block, left, right):
    return vertex("L", block, left), vertex("R", block, right)


def verify():
    edges = {edge("A", i, j) for i in range(6) for j in range(6) if i != j}
    edges.update(edge("B", i, (i + s) % 10) for i in range(10) for s in range(5))
    e_a, e_b = edge("A", 5, 4), edge("B", 9, 9)
    edges.remove(e_a)
    edges.remove(e_b)
    edges.update(((e_a[0], e_b[1]), (e_b[0], e_a[1])))

    adj = defaultdict(set)
    for u, v in edges:
        assert u[0] == "L" and v[0] == "R"
        adj[u].add(v)
        adj[v].add(u)
    assert len(edges) == 80
    assert Counter(v[0] for v in adj) == {"L": 16, "R": 16}
    assert all(len(neighbors) == 5 for neighbors in adj.values())
    root = next(iter(adj))
    seen = {root}
    queue = deque([root])
    while queue:
        for v in adj[queue.popleft()] - seen:
            seen.add(v)
            queue.append(v)
    assert seen == set(adj)

    internal = sum(u[1] == v[1] == "A" for u, v in edges)
    boundary = sum(u[1] != v[1] for u, v in edges)
    assert (internal, boundary) == (29, 2)
    possible_block_totals = range(internal, internal + boundary + 1)
    assert all(s % 4 for s in possible_block_totals)

    into_left = {edge("A", 0, j) for j in range(1, 5)}
    into_left.update(edge("B", 0, j) for j in range(4))
    into_left.update(edge("B", 5, j) for j in range(5, 9))
    assert into_left <= edges
    indegrees = Counter(u if (u, v) in into_left else v for u, v in edges)
    histogram = Counter(indegrees[v] for v in adj)
    assert histogram == {0: 13, 4: 15, 5: 4}
    winners = sum(indegrees[v] >= 4 for v in adj)
    assert winners == 19
    print("Connected, simple, 5-regular bipartite graph: 16 + 16 vertices, 80 edges.")
    print(f"Cut: {internal} internal edges, {boundary} boundary edges, sums {list(possible_block_totals)}.")
    print(f"Orientation: {winners} winners, indegree histogram {dict(sorted(histogram.items()))}.")


if __name__ == "__main__":
    verify()
