"""
A Theory of Justice, Checked in Lean: Z3 search.
Z3 searches for models and countermodels; Lean is the judge (RawlsTheoryOfJustice.lean).
Every model reported here is copied into the Lean file and checked there.

Bounds: 2 or 3 arrangements, 2 positions (lo, hi), 2 parties, goods and liberty indexes in 0..30.
The party's preference over (liberty, goods) bundles is fixed to one relation that satisfies the
threshold premise (P_LibPriority): above the threshold T = 3, liberty first; below it, goods first.
The utility used for conditions 2 and 3 is fixed per query and named there.
A `sat` answer is a real model; an `unsat` answer is only a hint (the general claim is proved in Lean).
Run: python3 rawls_z3.py
"""
from z3 import (Solver, EnumSort, Function, IntSort, If, And, Or, Not, Implies, sat)

T = 3
Pos, (lo, hi) = EnumSort('Pos', ['lo', 'hi'])
POS = [lo, hi]


def new(name, n_arr=2):
    Arr, arrs = EnumSort(f'Arr_{name}', [f'a{i}' for i in range(n_arr)])
    goods = Function(f'goods_{name}', Arr, Pos, IntSort())
    lib = Function(f'lib_{name}', Arr, Pos, IntSort())
    s = Solver()
    for a in arrs:
        for p in POS:
            s.add(goods(a, p) >= 0, goods(a, p) <= 30, lib(a, p) >= 0, lib(a, p) <= 30)
    return s, Arr, arrs, goods, lib


def maximin(arrs, goods, a):
    return And([Or([And([goods(b, p) <= goods(a, q) for q in POS]) for p in POS]) for b in arrs])


def better(l, x, l2, x2):
    """(l, x) strictly better than (l2, x2): liberty first above T, goods first below."""
    return If(And(x >= T, x2 >= T), Or(l > l2, And(l == l2, x > x2)), x > x2)


def maximin_r(arrs, goods, lib, a):
    return And([Or([And([Not(better(lib(b, p), goods(b, p), lib(a, q), goods(a, q))) for q in POS])
                    for p in POS]) for b in arrs])


def show(title, s, terms):
    r = s.check()
    print(f'\n== {title}: {r}')
    if r == sat:
        m = s.model()
        for t in terms:
            print('  ', t, '=', m.eval(t))
    return r


# Q0. Consistency: every Rawls premise at once (veil, maximin choice, fixed least advantaged,
# close-knitness, favorable conditions, threshold priority, unequal liberty never helps).
s, Arr, A, goods, lib = new('q0')
Party, (i0, i1) = EnumSort('Party', ['i0', 'i1'])
K, (k0, k1) = EnumSort('K', ['k0', 'k1'])
know = Function('know', Party, K)
choice = Function('choice', Party, Arr)
f = Function('f', K, Arr)
s.add(know(i0) == know(i1))                                   # V1 veil
s.add(choice(i0) == f(know(i0)), choice(i1) == f(know(i1)))   # V2 choice from knowledge
for i in (i0, i1):
    for a in A:
        s.add(Implies(choice(i) == a, And(maximin(A, goods, a), maximin_r(A, goods, lib, a))))
for a in A:
    s.add(goods(a, lo) <= goods(a, hi))                       # H_LoWorst
    for p in POS:
        s.add(goods(a, p) >= T)                               # favorable conditions
    s.add(Implies(lib(a, lo) != lib(a, hi),                   # H_UnequalNeverHelps
                  Or([And(lib(e, lo) == lib(e, hi), Or([lib(a, p) < lib(e, lo) for p in POS]))
                      for e in A])))
    for b in A:
        s.add(Implies(goods(a, lo) == goods(b, lo), goods(a, hi) == goods(b, hi)))  # close-knit
s.add(goods(A[0], lo) != goods(A[1], lo))                     # two genuinely different arrangements
show('Q0 all Rawls premises consistent', s,
     [goods(a, p) for a in A for p in POS] + [lib(a, p) for a in A for p in POS]
     + [choice(i0), choice(i1)])

# Q1. The veil does the work of unanimity: choice from knowledge, but parties know different things.
s = Solver()
know1 = Function('know1', Party, K)
choice1 = Function('choice1', Party, Arr)
f1 = Function('f1', K, Arr)
s.add(choice1(i0) == f1(know1(i0)), choice1(i1) == f1(know1(i1)), choice1(i0) != choice1(i1))
show('Q1 no veil, no unanimity', s, [know1(i0), know1(i1), choice1(i0), choice1(i1)])

# Q2. Maximin without close-knitness does not give the lexical difference principle.
s, Arr2, A2, goods2, lib2 = new('q2')
a, b = A2
for x in A2:
    s.add(goods2(x, lo) <= goods2(x, hi))
s.add(maximin(A2, goods2, a), goods2(b, lo) == goods2(a, lo), goods2(b, hi) > goods2(a, hi))
show('Q2 maximin but not lexical DP', s, [goods2(x, p) for x in A2 for p in POS])

# Q3. Pinned reading (hint only): with utility flat at and above a's guaranteed level g and lower
# below it, no arrangement beats a maximin a in expected utility (equal weights).
s, Arr3, A3, goods3, lib3 = new('q3')
a, b = A3
g = goods3(a, lo)
s.add(goods3(a, lo) <= goods3(a, hi), maximin(A3, goods3, a))
u = lambda x: If(x >= g, 0, -1)
s.add(u(goods3(b, lo)) + u(goods3(b, hi)) > u(goods3(a, lo)) + u(goods3(a, hi)))
show('Q3 pinned reading: something beats maximin (expect unsat)', s, [])

# Q4. Fixed adequate level g* = 4 below the maximin stipend: the difference principle ties a
# mixed conception, and condition 3 fails against it (no outcome of the mixed conception below g*).
s, Arr4, A4, goods4, lib4 = new('q4', 3)
dp, mx, ut = A4
u4 = lambda x: If(x >= 4, 0, -1)
eu = lambda x: u4(goods4(x, lo)) + u4(goods4(x, hi))
s.add(maximin(A4, goods4, dp), Not(maximin(A4, goods4, mx)))
s.add(goods4(dp, lo) == goods4(dp, hi))                       # DP: equal shares
s.add(goods4(mx, lo) >= 4, goods4(mx, hi) > goods4(dp, hi))   # mixed: floor kept, more on top
s.add(goods4(ut, lo) < 4, goods4(ut, hi) > goods4(mx, hi))    # utilitarian: no floor
s.add(eu(dp) == eu(mx), eu(ut) < eu(mx))
show('Q4 fixed level: DP ties mixed', s, [goods4(x, p) for x in A4 for p in POS])

# Q5. Loose condition 2 (some small value above the stipend 5): expected utility prefers the mixed conception.
s, Arr5, A5, goods5, lib5 = new('q5')
dp, mx = A5
u5 = lambda x: If(x <= 5, 10 * x, 50 + (x - 5))
s.add(goods5(dp, lo) == 5, goods5(dp, hi) == 5, goods5(mx, lo) < 5)
s.add(u5(goods5(mx, lo)) + u5(goods5(mx, hi)) > u5(goods5(dp, lo)) + u5(goods5(dp, hi)))
show('Q5 loose condition 2: EU prefers mixed', s, [goods5(x, p) for x in A5 for p in POS])

# Q6. Harsanyi: equal chances, risk-neutral, picks a non-maximin arrangement.
s, Arr6, A6, goods6, lib6 = new('q6')
a, b = A6
for x in A6:
    s.add(goods6(x, lo) <= goods6(x, hi))
s.add(maximin(A6, goods6, a), Not(maximin(A6, goods6, b)))
s.add(goods6(b, lo) + goods6(b, hi) > goods6(a, lo) + goods6(a, hi))
show('Q6 Harsanyi: equal chances pick utility', s, [goods6(x, p) for x in A6 for p in POS])

# Q7. Below the threshold, maximin trades liberty for goods (one position suffices; lo stands for it).
s, Arr7, A7, goods7, lib7 = new('q7')
a, b = A7
for x in A7:
    s.add(goods7(x, lo) == goods7(x, hi), lib7(x, lo) == lib7(x, hi))
s.add(maximin_r(A7, goods7, lib7, b), Not(maximin_r(A7, goods7, lib7, a)), lib7(b, lo) < lib7(a, lo))
show('Q7 unfavorable: liberty traded for goods', s,
     [goods7(x, lo) for x in A7] + [lib7(x, lo) for x in A7])

# Q8. Favorable conditions, but an unequal scheme raises everyone's liberty: maximin picks it.
s, Arr8, A8, goods8, lib8 = new('q8')
a, b = A8
for x in A8:
    for p in POS:
        s.add(goods8(x, p) == T)
s.add(lib8(a, lo) == lib8(a, hi), maximin_r(A8, goods8, lib8, b), Not(maximin_r(A8, goods8, lib8, a)),
      lib8(b, lo) != lib8(b, hi))
show('Q8 favorable: unequal liberty chosen', s, [lib8(x, p) for x in A8 for p in POS])
