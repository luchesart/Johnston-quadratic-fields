"""Rigorous rational enclosures for Johnston's two quadratic-field cutoffs.

Run with Python 3.8 or later. All numbers used to assert signs are rational.
"""
from fractions import Fraction as F
from math import isqrt

SCALE = 10**26
TERMS = 40


def outward(a, b):
    """Round an interval outwards to a fixed rational grid."""
    assert a <= b
    return F((a*SCALE).__floor__(), SCALE), F((b*SCALE).__ceil__(), SCALE)


def sqrt_bounds(d):
    q = isqrt(d*SCALE*SCALE)
    return F(q, SCALE), F(q+1, SCALE)


def log_small(t):
    assert 1 <= t <= 2
    y = (t-1)/(t+1)
    j = 2*TERMS + 1
    partial = 2*sum(y**(2*i+1)/(2*i+1) for i in range(TERMS))
    tail = 2*y**j/(j*(1-y*y))
    return outward(partial, partial+tail)


LOG2 = log_small(F(2))


def log_bounds(t):
    t = F(t)
    assert t >= 1
    k = 0
    while t > 2:
        t /= 2
        k += 1
    lo, hi = log_small(t)
    return outward(lo+k*LOG2[0], hi+k*LOG2[1])


def exp_bounds(t):
    assert 0 <= t < 4
    term = total = F(1)
    for j in range(1, TERMS+1):
        term *= t / j
        total += term
    tail = term*t/(TERMS+1)/(1-t/(TERMS+2))
    return outward(total, total+tail)


def gamma_bounds(n=200000):
    h = sum(SCALE // k for k in range(1, n+1))
    lo, hi = log_bounds(n)
    # Sum the convex trapezoid errors for 1/t on [k,k+1], starting at n.
    tail = F(1, 6*n**3) + F(1, 12*n*n)
    return outward(F(h,SCALE)-hi-F(1,2*n),
                   F(h+n,SCALE)-lo-F(1,2*n)+tail)


def prime_norms(d, n):
    """Quadratic splitting law; count both ideals over a split prime."""
    norms = []
    for p in range(2,n+1):
        if any(p%a == 0 for a in range(2,isqrt(p)+1)):
            continue
        if p == d:
            norms.append(p)
        elif p == 2:
            assert d % 8 == 5
            if p*p <= n:
                norms.append(p*p)
        elif pow(d % p, (p-1)//2, p) == 1:
            norms.extend((p,p))
        elif p*p <= n:
            norms.append(p*p)
    return sorted(norms)


def product(norms, n):
    value = F(1)
    for q in norms:
        if q <= n:
            value *= F(q,q-1)
    return value


def display(interval, digits=10):
    """Outward decimal rounding for the positive intervals in this file."""
    scale = 10**digits
    lo = (interval[0]*scale).__floor__()
    hi = (interval[1]*scale).__ceil__()
    return '['+', '.join(f'{v//scale}.{v%scale:0{digits}d}' for v in (lo,hi))+']'


def audit():
    g_lo, g_hi = gamma_bounds()
    eg_lo, eg_hi = exp_bounds(g_lo)[0], exp_bounds(g_hi)[1]
    cases = [
        (5, 1, 4, 28, F(766,1000), F(7668,10000), F(15,4), 7665894932, 36857688104),
        (13, 3, 3, 16, F(118,100), F(1181,1000), F(5,2), 11803797254, 23330700118),
    ]
    for d, k, q, first, lower, upper, witness, c_grid, t_grid in cases:
        s_lo, s_hi = sqrt_bounds(d)
        unit_lo, unit_hi = (k+s_lo)/2, (k+s_hi)/2
        k_lo, k_hi = outward(2*log_bounds(unit_lo)[0]/s_hi, 2*log_bounds(unit_hi)[1]/s_lo)
        c_lo, c_hi = outward(eg_lo*k_lo, eg_hi*k_hi)
        t_lo, t_hi = exp_bounds(1/c_hi)[0], exp_bounds(1/c_lo)[1]
        assert lower < c_lo <= c_hi < upper
        assert F(c_grid, 10**10) < c_lo <= c_hi < F(c_grid+1, 10**10)
        assert F(t_grid, 10**10) < t_lo <= t_hi < F(t_grid+1, 10**10)
        assert 2 < t_lo < t_hi < witness < q
        norms = prime_norms(d,first)
        assert min(norms) == q
        assert product(norms,q) > c_hi*log_bounds(q)[1]
        for n in range(2,first+1):
            prod = product(norms,n)
            log_lo, log_hi = log_bounds(n)
            assert (prod > c_hi*log_hi if n < first else prod < c_lo*log_lo)
        if d == 5:
            assert product(norms,27) - upper*log_bounds(27)[1] > F(58,100000)
            assert product(norms,28) - lower*log_bounds(28)[0] < -F(246,10000)
        else:
            assert product(norms,16) - lower*log_bounds(16)[0] < -F(21,1000)
        print(f'D={d}, residue {display((k_lo,k_hi))}, C {display((c_lo,c_hi))}, crossing {display((t_lo,t_hi))}')
        print('Prime-ideal norms:', norms)
        print('First negative integer and product:', first, product(norms,first))


if __name__ == '__main__':
    audit()
