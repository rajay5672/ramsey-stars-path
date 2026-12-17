"""The values claimed by the paper (and the results it quotes), written from the
paper's text, for R(K_{1,n_1},...,K_{1,n_c}, P_m) as a function of (m, Sigma, ell).

paper_value(m, S, ell) returns (value, source) or (None, reason).
For triples in W it returns (F, 'W') -- the conjectural value; flag separately.
"""


def params(m, S):
    s, k = divmod(S, m - 1)
    return s, k


def gap_quantities(m, S):
    s, k = params(m, S)
    j1 = m - 1 - k
    j2 = S // (s + 1)
    E = S - (s + 1) * j2
    u = m - 1 - j2
    f = E // u
    r = E - f * u
    Dstar = j2 * E + u * u * f + r * r
    return dict(s=s, k=k, j1=j1, j2=j2, E=E, u=u, f=f, r=r, Dstar=Dstar)


def in_gap_range(m, S):
    s, k = params(m, S)
    return m >= 5 and s >= 1 and 2 <= k <= m - 2 and s + k <= m - 3


def F_value(m, S, ell):
    q = gap_quantities(m, S)
    j1, j2, Dstar, E = q['j1'], q['j2'], q['Dstar'], q['E']
    if j1 >= j2:
        return S + m - q['k'], False
    if (S + j2) % 2 == 0 or ell <= Dstar:
        inW = ((S + j2) % 2 == 1) and (E * (j2 + 1) < ell <= Dstar)
        return S + j2 + 1, inW
    return S + j2, False


def paper_value(m, S, ell, allodd=None):
    """allodd: True iff all n_i odd (ell==0). Kept for Wang (c2)."""
    if allodd is None:
        allodd = (ell == 0)
    assert m >= 5
    s, k = params(m, S)
    if m >= S + 1:
        return max(m, 2 * S + 1), 'Wang(c1)'
    if k == 0:
        if (m + S) % 2 == 1:
            return S + m, 'ZZ95'
        return (S + m if allodd else S + m - 1), 'Wang(c2)'
    if k == 1:
        return S + m - 1, 'Wang(c3)'
    T = (s + k + 2 - m) * (m - 1)
    if s + k >= m - 2:
        if (m + S) % 2 == 0:
            return S + m - 1, 'ZH(1)'
        return (S + m - 1 if ell <= T else S + m - 2), 'Thm1.2'
    # remaining range
    F, inW = F_value(m, S, ell)
    return F, ('W' if inW else 'Thm8.2')
