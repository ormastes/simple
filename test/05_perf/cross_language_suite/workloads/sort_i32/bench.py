from array import array
import sys

def decimal(value, limit):
    if not value or len(value) > len(str(limit)) or not value.isascii() or not value.isdecimal():
        return -1
    result = int(value)
    return result if str(result) == value and result <= limit else -1

def heap_sort(items):
    start = len(items) // 2
    end = len(items)
    while end > 1:
        root = 0
        if start > 0:
            start -= 1
            root = start
        else:
            end -= 1
            items[0], items[end] = items[end], items[0]
        value = items[root]
        while root * 2 + 1 < end:
            child = root * 2 + 1
            if child + 1 < end and items[child] < items[child + 1]:
                child += 1
            if items[child] <= value:
                break
            items[root] = items[child]
            root = child
        items[root] = value

if len(sys.argv) != 3:
    sys.exit(2)
n = decimal(sys.argv[1], 1000000)
distribution = decimal(sys.argv[2], 3)
if n < 0 or distribution < 0:
    sys.exit(2)
values = array("i")
state = 1234567
for i in range(n):
    state = state * 48271 % 2147483647
    value = state % 65536
    if distribution == 1:
        value = i
    elif distribution == 2:
        value = n - 1 - i
    elif distribution == 3:
        value = state % 16
    values.append(value)
total = sum(values)
ordered = values[:]
heap_sort(ordered)
digest = 0
sorted_total = 0
for i, value in enumerate(ordered):
    if i and ordered[i - 1] > value:
        sys.exit(1)
    sorted_total += value
    digest = (digest * 131 + value) % 1000000007
if sorted_total != total:
    sys.exit(1)
print(f"sort_i32={digest},{total}")
