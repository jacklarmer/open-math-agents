"""Check the explicit cycle lengths, vertex usage and signed differences."""
from collections import Counter


def check(exponent):
    modulus = 11 * 19 ** exponent
    size = modulus + 3
    fixed = (modulus - 2) // 3
    extra = {fixed: modulus + 2, modulus + 2: modulus,
             modulus: modulus + 1, modulus + 1: fixed}

    def successor(x):
        if x in extra:
            return extra[x]
        return (-2 * x - 2) % modulus

    visited = bytearray(size)
    differences = bytearray(2 * size - 1)
    lengths = Counter()
    for start in range(size):
        if visited[start]:
            continue
        x = start
        length = 0
        while not visited[x]:
            visited[x] = 1
            y = successor(x)
            index = y - x + size - 1
            assert 0 <= y < size and y != x and not differences[index]
            differences[index] = 1
            x = y
            length += 1
        assert x == start
        lengths[length] += 1
    expected = Counter({4: 1, 5: 2})
    for i in range(exponent):
        expected[9 * 19 ** i] += 2
        expected[45 * 19 ** i] += 4
    assert lengths == expected and sum(differences) == size
    return size, dict(sorted(lengths.items()))


if __name__ == "__main__":
    for exponent in range(5):
        size, lengths = check(exponent)
        print(f"a={exponent}  vertices={size}  cycle multiplicities={lengths}")
