"""Rebuild the checked Goldilocks extension traces. Pass the output Lean path."""

from pathlib import Path
import sys

modulus = 0xffffffff00000001
degrees = {
    2: ("Two", 7, [18081566051660590251, 16121475356294670766],
        [2, 3, 5, 7, 17, 179, 257, 65537, 7361031152998637]),
    5: ("Five", 3, [2, 1, 0, 0, 0],
        [2, 3, 5, 17, 257, 45971, 65537, 255006435240067831,
         280083648770327405561, 7053197395277272939628824863222181]),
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
import StarkFieldGen.Field.Goldilocks

namespace StarkFieldGen.Goldilocks
open Binomial.Powers

''')
    for d, (label, w, a, primes) in degrees.items():
        name = 'degree' + label + 'Generator'
        out.write(f'def {name} : Words {d} := {vector(a)}\n\n')
        for q in [None, *primes]:
            exp_str = f'(p ^ {d} - 1)' if q is None else f'((p ^ {d} - 1) / {q})'
            exp = modulus**d - 1
            if q is not None:
                exp //= q
            rows, result = checkpoints(a, w, exp)
            identity = [1] + [0] * (d - 1)
            assert (result == identity) == (q is None), (d, q, result)
            label_suffix = 'Full' if q is None else f'Div{q}'
            assertion_name = f'degree{label}{label_suffix}'
            out.write(f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem {assertion_name} :
    eval (p := p) (w := {w}) {name} ^ {exp_str} = eval (p := p) (w := {w}) {vector(result)} :=
  checkedPower (by decide) {name} {exp_str} [
''')
            out.write(',\n'.join(f'    ⟨{vector(base)}, {vector(acc)}, {e}⟩' for base, acc, e in rows))
            out.write('\n  ] (by decide +kernel)\n\n')
    out.write('end StarkFieldGen.Goldilocks\n')
