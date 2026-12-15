"""Rebuild the checked BabyBear extension traces. Pass the output Lean path."""

from pathlib import Path
import sys

modulus = 0x78000001
degrees = {
    4: ("Four", 11, 8, [2, 3, 5, 31, 97, 12241, 32472031, 1706804017873]),
    5: ("Five", 2, 8, [2, 3, 5, 26321, 1081891, 115384818561587951104978331]),
    8: ("Eight", 11, 5, [2, 3, 5, 17, 31, 97, 12241, 32472031, 1666201, 74565857, 1706804017873, 3889181823063218424889]),
}


def multiply(a, b, w):
    degree = len(a)
    result = [0] * degree
    for i, a_word in enumerate(a):
        for j, b_word in enumerate(b):
            quotient, k = divmod(i + j, degree)
            result[k] = (result[k] + a_word * b_word * w**quotient) % modulus
    return result


def checkpoints(a, w, exp):
    acc = [1] + [0] * (len(a) - 1)
    states = []
    while exp:
        for _ in range(4):
            if exp % 2:
                acc = multiply(acc, a, w)
            a = multiply(a, a, w)
            exp //= 2
        states.append((a, acc, exp))
    return states, acc


def vector(words):
    return '#v' + str(words)


target = Path(sys.argv[1])
with target.open('w') as out:
    out.write('''import StarkFieldGen.Field.BinomialPowerTrace

namespace StarkFieldGen.BabyBear
open BinomialPowers

''')
    for d, (label, w, constant, primes) in degrees.items():
        a = [constant, 1] + [0] * (d - 2)
        name = 'degree' + label + 'Generator'
        out.write(f'def {name} : Words {d} := {vector(a)}\n\n')
        for q in [None, *primes]:
            exp_str = f'(p ^ {d} - 1)' if q is None else f'((p ^ {d} - 1) / {q})'
            exp = modulus**d - 1
            if q is not None:
                exp //= q
            rows, result = checkpoints(a, w, exp)
            label_suffix = 'Full' if q is None else f'Div{q}'
            assertion_name = f'degree{label}{label_suffix}'
            out.write(f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem {assertion_name} :
    eval (w := {w}) {name} ^ {exp_str} = eval (w := {w}) {vector(result)} :=
  checkedPower (by decide) {name} {exp_str} [
''')
            out.write(',\n'.join(f'    ⟨{vector(base)}, {vector(acc)}, {e}⟩' for base, acc, e in rows))
            out.write('\n  ] (by decide +kernel)\n\n')
    out.write('end StarkFieldGen.BabyBear\n')
