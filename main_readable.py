import sys, os, json, urllib.request
W = [155, 82, 76, 3, 1, 10, 3, 4, 14, 6, 5, 14]
FULL = 0xFFFFFFFF
EVEN = 0x0F0F0F0F
ODD = 0xF0F0F0F0
CAP = 20000
MATE = 100000
INF = 1000000
ADV = 3
def NE(x): return (((x & EVEN) << 4) | ((x & ODD & ~0x80808080) << 5)) & FULL
def NW(x): return (((x & EVEN & ~0x01010101) << 3) | ((x & ODD) << 4)) & FULL
def SE(x): return ((x & EVEN) >> 4) | ((x & ODD & ~0x80808080) >> 3)
def SW(x): return (((x & EVEN & ~0x01010101) >> 5) | ((x & ODD) >> 4))
DIRS = (NE, NW, SE, SW)
RK0 = 0x0000000F
RK7 = 0xF0000000
RK6 = 0x0F000000
RK1 = 0x000000F0
EDGE = 0x81818181
CTR = 0x00666600
BG = (0x0000000A, 0x50000000)
NAMES = [chr(97 + 2 * (i % 4) + ((i // 4) % 2)) + str(i // 4 + 1) for i in range(32)]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b
def parse(pos):
    s = pos.split()
    p = s[0]
    b = w = k = 0
    for i, ch in enumerate(p):
        if ch == 'b': b |= 1 << i
        elif ch == 'B': b |= 1 << i; k |= 1 << i
        elif ch == 'w': w |= 1 << i
        elif ch == 'W': w |= 1 << i; k |= 1 << i
    return b, w, k, (0 if s[1] == 'b' else 1), (int(s[2]) if len(s) > 2 else 0)
TS = 131072
TM = 131071
tk = [0] * TS
tm = [None] * TS
ts = [0] * TS
td = [-1] * TS
tf = [0] * TS
hist = [0] * 2048
kill = [[None, None] for _ in range(128)]
N = [0]
LB = [63]
def tkey(b, w, k, sd, ncp):
    return (b << 65) | (w << 33) | (k << 1) | sd | (min(ncp, 63) << 97) | (LB[0] << 103)
def _mob(mn, kk, en, e, fw):
    q = c = 0
    for D in fw:
        q += (D(mn) & e).bit_count()
        c += (D(D(mn) & en) & e).bit_count()
    for D in DIRS:
        q += (D(kk) & e).bit_count()
        c += (D(D(kk) & en) & e).bit_count()
    return q + c
def mob(b, w, k, side):
    e = ~(b | w) & FULL
    if side == 0:
        return _mob(b & ~k, b & k, w, e, (NE, NW)) - _mob(w & ~k, w & k, b, e, (SE, SW))
    return _mob(w & ~k, w & k, b, e, (SE, SW)) - _mob(b & ~k, b & k, w, e, (NE, NW))
def supp(bb, side):
    if side == 0:
        return ((NE(bb) | NW(bb)) & bb).bit_count()
    return ((SE(bb) | SW(bb)) & bb).bit_count()
def adv(mn, black):
    s = 0
    for r in range(8):
        s += (r if black else 7 - r) * ((mn >> (4 * r)) & 15).bit_count()
    return s
def mopup(b, w, k, side, mat):
    if mat == 0:
        return 0
    if mat > 0:
        sk = (b & k) if side == 0 else (w & k)
        wk = (w & k) if side == 0 else (b & k)
        sg = 1
    else:
        sk = (w & k) if side == 0 else (b & k)
        wk = (b & k) if side == 0 else (w & k)
        sg = -1
    if not sk or not wk:
        return 0
    e = 0
    for sq in bits(wk):
        r, f = sq // 4, 2 * (sq % 4) + ((sq // 4) % 2)
        if f == 0 or f == 7:
            e += W[9]
        if sq in (0, 3, 28, 31):
            e += W[9]
    d = 99
    for a in bits(sk):
        ra, fa = a // 4, 2 * (a % 4) + ((a // 4) % 2)
        for c in bits(wk):
            rc, fc = c // 4, 2 * (c % 4) + ((c // 4) % 2)
            dd = abs(ra - rc) + abs(fa - fc)
            if dd < d:
                d = dd
    if d < 7:
        e += W[10] * (7 - d)
    return sg * e
def evaluate(b, w, k, side, ncp, mm=None):
    bm, bk, wm, wk = b & ~k, b & k, w & ~k, w & k
    if side == 0:
        mm_, mk, om, ok, mb, ob = bm, bk, wm, wk, b, w
    else:
        mm_, mk, om, ok, mb, ob = wm, wk, bm, bk, w, b
    mym = 100 * mm_.bit_count() + W[0] * mk.bit_count()
    opm = 100 * om.bit_count() + W[0] * ok.bit_count()
    mat = mym - opm
    tot = mym + opm
    s = mat
    if tot > 0:
        if mat > 0:
            s += mat * W[1] // tot
        elif mat < 0:
            s += mat * W[2] // tot
    s += ADV * (adv(mm_, side == 0) - adv(om, side == 1))
    s += W[3] * ((mb & CTR).bit_count() - (ob & CTR).bit_count())
    s -= W[4] * ((mb & EDGE).bit_count() - (ob & EDGE).bit_count())
    s += W[5] * ((mb & BG[side]).bit_count() - (ob & BG[1 - side]).bit_count())
    if mm is None:
        s += W[6] * mob(b, w, k, side)
    else:
        e = ~(b | w) & FULL
        if side == 0:
            om_ = _mob(w & ~k, w & k, b, e, (SE, SW))
        else:
            om_ = _mob(b & ~k, b & k, w, e, (NE, NW))
        s += W[6] * (mm - om_)
    s += W[7] * (supp(mb, side) - supp(ob, 1 - side))
    pr = RK6 if side == 0 else RK1
    po = RK1 if side == 0 else RK6
    s += W[8] * ((mm_ & pr).bit_count() - (om & po).bit_count())
    if (b | w).bit_count() <= 8:
        s += mopup(b, w, k, side, mat)
    if ncp >= W[11]:
        s = s * (40 - ncp) // (40 - W[11])
    return s
def _has_cap(b, w, k, side):
    e = ~(b | w) & FULL
    if side == 0:
        mn, kk, en, fw = b & ~k, b & k, w, (NE, NW)
    else:
        mn, kk, en, fw = w & ~k, w & k, b, (SE, SW)
    if mn:
        for D in fw:
            if D(D(mn) & en) & e:
                return True
    if kk:
        for D in DIRS:
            if D(D(kk) & en) & e:
                return True
    return False
def _dfs(start, cur, b, w, k, side, dirs, prank, path, cv, out):
    e = ~(b | w) & FULL
    en = w if side == 0 else b
    cb = 1 << cur
    opts = []
    for D in dirs:
        adj = D(cb)
        if adj & en:
            land = D(adj)
            if land & e:
                opts.append((adj.bit_length() - 1, land.bit_length() - 1))
    if not opts:
        if len(path) > 1:
            out.append((''.join(path), b, w, k, cv, 0, start, cur))
        return
    for (ov, ld) in opts:
        vv = W[0] if (k >> ov) & 1 else 100
        isk = (k >> cur) & 1
        if side == 0:
            nb = (b & ~(1 << cur)) | (1 << ld)
            nw = w & ~(1 << ov)
        else:
            nw = (w & ~(1 << cur)) | (1 << ld)
            nb = b & ~(1 << ov)
        nk = k & ~(1 << ov) & ~(1 << cur)
        if isk:
            nk |= (1 << ld)
            path.append(NAMES[ld])
            _dfs(start, ld, nb, nw, nk, side, dirs, prank, path, cv + vv, out)
            path.pop()
        elif (1 << ld) & prank:
            nk |= (1 << ld)
            out.append((''.join(path) + NAMES[ld], nb, nw, nk, cv + vv, 1, start, ld))
        else:
            path.append(NAMES[ld])
            _dfs(start, ld, nb, nw, nk, side, dirs, prank, path, cv + vv, out)
            path.pop()
def gen_moves(b, w, k, side):
    if side == 0:
        men, kings, fwd, prank = b & ~k, b & k, (NE, NW), RK7
    else:
        men, kings, fwd, prank = w & ~k, w & k, (SE, SW), RK0
    if _has_cap(b, w, k, side):
        caps = []
        for s in bits(men | kings):
            dirs = DIRS if (k >> s) & 1 else fwd
            _dfs(s, s, b, w, k, side, dirs, prank, [NAMES[s]], 0, caps)
        return caps
    e = ~(b | w) & FULL
    out = []
    inv = (SW, SE) if side == 0 else (NW, NE)
    for j in range(2):
        t = fwd[j](men) & e
        while t:
            tb = t & -t
            ti = tb.bit_length() - 1
            t ^= tb
            sb = inv[j](tb)
            s = sb.bit_length() - 1
            if side == 0:
                nb = (b & ~sb) | tb
                nw = w
            else:
                nw = (w & ~sb) | tb
                nb = b
            nk = k
            pr = 0
            if tb & prank:
                nk = k | tb
                pr = 1
            out.append((NAMES[s] + NAMES[ti], nb, nw, nk, 0, pr, s, ti))
    for j in range(4):
        t = DIRS[j](kings) & e
        while t:
            tb = t & -t
            ti = tb.bit_length() - 1
            t ^= tb
            sb = (SW, SE, NW, NE)[j](tb)
            s = sb.bit_length() - 1
            if side == 0:
                nb = (b & ~sb) | tb
                nw = w
            else:
                nw = (w & ~sb) | tb
                nb = b
            nk = (k & ~sb) | tb
            out.append((NAMES[s] + NAMES[ti], nb, nw, nk, 0, 0, s, ti))
    return out
class BudgetOut(Exception):
    pass
def order(moves, side, ply, ttm):
    sc = []
    for mv in moves:
        ms, nb, nw, nk, cv, pr, fr, to = mv
        v = cv * 100 + hist[side * 1024 + fr * 32 + to]
        if pr:
            v += 5000
        if kill[ply][0] == ms or kill[ply][1] == ms:
            v += 4000
        sc.append((-v, mv))
    sc.sort(key=lambda x: x[0])
    out = [mv for _, mv in sc]
    if ttm is not None:
        for i, mv in enumerate(out):
            if mv[0] == ttm:
                out.insert(0, out.pop(i))
                break
    return out
def qsearch(b, w, k, side, ncp, alpha, beta, ply, qp):
    N[0] += 1
    if N[0] >= CAP:
        raise BudgetOut()
    if ncp >= 40:
        return 0
    if qp >= 32:
        return evaluate(b, w, k, side, ncp)
    moves = gen_moves(b, w, k, side)
    if not moves:
        return -MATE + ply
    caps = [m for m in moves if m[4] > 0]
    if not caps:
        return evaluate(b, w, k, side, ncp, len(moves))
    best = -INF
    a = alpha
    for mv in sorted(caps, key=lambda m: -m[4]):
        ms, nb, nw, nk, cv, pr, fr, to = mv
        s = -qsearch(nb, nw, nk, 1 - side, 0, -beta, -a, ply + 1, qp + 1)
        if s > best:
            best = s
        if s > a:
            a = s
        if a >= beta:
            break
    return best
def negamax(b, w, k, side, ncp, depth, alpha, beta, ply):
    N[0] += 1
    if N[0] >= CAP:
        raise BudgetOut()
    if ncp >= 40:
        return 0
    key = tkey(b, w, k, side, ncp)
    idx = key & TM
    ttm = None
    if tk[idx] == key:
        ttm = tm[idx]
        if td[idx] >= depth:
            s0 = ts[idx]
            if s0 > MATE - 1000:
                s0 -= ply
            elif s0 < -MATE + 1000:
                s0 += ply
            if tf[idx] == 1:
                return s0
            if tf[idx] == 2 and s0 >= beta:
                return s0
            if tf[idx] == 3 and s0 <= alpha:
                return s0
    moves = gen_moves(b, w, k, side)
    if not moves:
        return -MATE + ply
    if len(moves) == 1 and depth < 64:
        depth += 1
    if depth <= 0:
        caps = [m for m in moves if m[4] > 0]
        if not caps:
            return evaluate(b, w, k, side, ncp, len(moves))
        best = -INF
        a = alpha
        for mv in sorted(caps, key=lambda m: -m[4]):
            ms, nb, nw, nk, cv, pr, fr, to = mv
            s = -qsearch(nb, nw, nk, 1 - side, 0, -beta, -a, ply + 1, 1)
            if s > best:
                best = s
            if s > a:
                a = s
            if a >= beta:
                break
        return best
    ordered = order(moves, side, ply, ttm)
    best = -INF
    bestmv = None
    a = alpha
    oa = alpha
    for i, mv in enumerate(ordered):
        ms, nb, nw, nk, cv, pr, fr, to = mv
        nn = 0 if cv > 0 else ncp + 1
        isk = kill[ply][0] == ms or kill[ply][1] == ms
        if depth >= 3 and i >= 3 and cv == 0 and not isk:
            s = -negamax(nb, nw, nk, 1 - side, nn, depth - 2, -a - 1, -a, ply + 1)
            if s > a:
                s = -negamax(nb, nw, nk, 1 - side, nn, depth - 1, -beta, -a, ply + 1)
        elif i == 0:
            s = -negamax(nb, nw, nk, 1 - side, nn, depth - 1, -beta, -a, ply + 1)
        else:
            s = -negamax(nb, nw, nk, 1 - side, nn, depth - 1, -a - 1, -a, ply + 1)
            if a < s < beta:
                s = -negamax(nb, nw, nk, 1 - side, nn, depth - 1, -beta, -a, ply + 1)
        if s > best:
            best = s
            bestmv = mv
        if s > a:
            a = s
            if cv == 0:
                hist[side * 1024 + fr * 32 + to] += depth * depth
        if a >= beta:
            if cv == 0 and kill[ply][0] != ms:
                kill[ply][1] = kill[ply][0]
                kill[ply][0] = ms
            break
    if bestmv is not None:
        sv = best
        if sv > MATE - 1000:
            sv += ply
        elif sv < -MATE + 1000:
            sv -= ply
        if best >= beta:
            fl = 2
        elif best <= oa:
            fl = 3
        else:
            fl = 1
        tk[idx] = key
        tm[idx] = bestmv[0]
        ts[idx] = sv
        td[idx] = depth
        tf[idx] = fl
    return best
def search_root(b, w, k, side, ncp, depth, alpha, beta):
    moves = gen_moves(b, w, k, side)
    if not moves:
        return -MATE, None
    key = tkey(b, w, k, side, ncp)
    idx = key & TM
    ttm = tm[idx] if tk[idx] == key else None
    ordered = order(moves, side, 0, ttm)
    best = -INF
    bestmv = None
    a = alpha
    for i, mv in enumerate(ordered):
        ms, nb, nw, nk, cv, pr, fr, to = mv
        nn = 0 if cv > 0 else ncp + 1
        if i == 0:
            s = -negamax(nb, nw, nk, 1 - side, nn, depth - 1, -beta, -a, 1)
        else:
            s = -negamax(nb, nw, nk, 1 - side, nn, depth - 1, -a - 1, -a, 1)
            if a < s < beta:
                s = -negamax(nb, nw, nk, 1 - side, nn, depth - 1, -beta, -a, 1)
        if s > best:
            best = s
            bestmv = mv
        if s > a:
            a = s
        if a >= beta:
            break
    return best, bestmv
def search_move(b, w, k, side, ncp, tp=0):
    global tk, tm, ts, td, tf, hist, kill
    LB[0] = min(400 - tp, 63) if tp > 0 else 63
    tk = [0] * TS
    tm = [None] * TS
    ts = [0] * TS
    td = [-1] * TS
    tf = [0] * TS
    hist = [0] * 2048
    kill = [[None, None] for _ in range(128)]
    N[0] = 0
    moves = gen_moves(b, w, k, side)
    if not moves:
        return None, -MATE, 0
    bestmv = moves[0]
    best = 0
    depth = 1
    while depth <= 64:
        try:
            if depth >= 4:
                lo, hi = best - 35, best + 35
                s, mv = search_root(b, w, k, side, ncp, depth, lo, hi)
                if s <= lo or s >= hi:
                    s, mv = search_root(b, w, k, side, ncp, depth, -INF, INF)
            else:
                s, mv = search_root(b, w, k, side, ncp, depth, -INF, INF)
            if mv is not None:
                best, bestmv = s, mv
            depth += 1
        except BudgetOut:
            break
    return bestmv[0], best, N[0]
def post(path, body):
    url = os.environ.get("MAKEFUN_ENV_URL", "") + path
    req = urllib.request.Request(url, data=json.dumps(body).encode(), headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req) as r:
        return json.load(r)
def main():
    while True:
        g = post("/game", {})
        if g.get("status") == "done":
            return
        pos = g["position"]
        legal = g.get("legal_moves", [])
        if not legal:
            continue
        if len(legal) == 1:
            mv = legal[0]
        else:
            b, w, k, side, ncp = parse(pos)
            mv, sc, nd = search_move(b, w, k, side, ncp, g.get("plies", 0))
            if mv is None or mv not in legal:
                mv = legal[0]
        post("/move", {"game": g["game"], "move": mv})
if __name__ == "__main__":
    main()
