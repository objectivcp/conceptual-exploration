"""Write hall81.json: a Hall triple system with 81 elements as a magma, x * y being the third point of the line through x
and y, and x * x = x. The elements are the vectors of length 4 over the integers mod 3."""
import itertools
import json


def product(x, y):
    twist = (x[0] - y[0]) * (x[1] * y[2] - x[2] * y[1])
    return tuple((-a - b + (twist if i == 3 else 0)) % 3 for i, (a, b) in enumerate(zip(x, y)))


elements = list(itertools.product(range(3), repeat=4))
table = [[elements.index(product(x, y)) for y in elements] for x in elements]
with open("hall81.json", "w") as file:
    json.dump([{"name": "Hall triple system", "table": table}], file)
