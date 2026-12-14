import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
STUB = (len(sys.argv) > 1 and sys.argv[1] == 'stub')
OUT = os.path.join(REPO, 'E2', 'S58')
os.makedirs(OUT, exist_ok=True)
plan = json.load(open(os.path.join(HERE, 'plan.json')))
chains = plan['chains']
# kernel memory grows about 1 GB per witness entry at L = 6000 (roughly as L^2) and is released after
# each theorem: cut each witness chunk into pieces of weight <= BUDGET (in units of an L = 6000 entry)
BUDGET = 1.5
MAXPIECE = 40
import re
recs = []
for line in open(os.path.join(REPO, 'E2', 'SparseData.lean')):
    mt = re.match(r'\s*\((\d+), \[([\d, ]*)\], \[([\d, ]*)\]\)', line)
    if mt:
        L = int(mt.group(1))
        recs.append({'L': L, 'wit_z': [int(x) for x in mt.group(2).split(',') if x.strip()],
                     'wit_w': [int(x) for x in mt.group(3).split(',') if x.strip()]})
recs.sort(key=lambda r: r['L'])
assert [r['L'] for r in recs] == list(range(3, 6001))
chunks = json.load(open(os.path.join(HERE, 'chunks.json')))
def contiguous(parts):
    parts = sorted(parts, key=lambda m: m[1])
    out = []
    for idx, m in enumerate(parts):
        lo = 0 if idx == 0 else out[-1][3] + 1
        hi = 6000 if idx == len(parts) - 1 else m[3]
        out.append((m[0], m[1], lo, hi))
    return out
allmods = [m for ch in chains for m in ch]
rz = contiguous([m for m in allmods if m[0] == 'RZ'])
rw = contiguous([m for m in allmods if m[0] == 'RW'])
rng = {(t, i): (lo, hi) for (t, i, lo, hi) in rz + rw}
ends = []
# rescan chains: the R modules of each planned chain, in order
for ch in chains:
    prev = 'E2.SparseFinal'
    for m in ch:
        t, i = m[0], m[1]
        if t == 'W':
            continue
        name = f'{t}{i}'
        lines = [f'import {prev}', '', 'namespace Erdos10.E2.BPSW', '']
        lo, hi = rng[(t, i)]
        tac = 'sorry' if STUB else 'native_decide'
        lines += ['set_option maxHeartbeats 0 in']
        if t == 'RZ':
            lines += [f'theorem rz{i} : ∀ L ∈ zL2, {lo} ≤ L → L ≤ {hi} → rescanZ L = true := by',
                      f'  have h : (zL2.filter fun L => decide ({lo} ≤ L ∧ L ≤ {hi})).all rescanZ = true := by {tac}',
                      f'  intro L hL h1 h2',
                      f'  exact (List.all_eq_true.mp h) L (List.mem_filter.mpr ⟨hL, by simp [h1, h2]⟩)']
        else:
            lines += [f'theorem rw{i} : ∀ L ∈ wL4, {lo} ≤ L → L ≤ {hi} → rescanW L = true := by',
                      f'  have h : (wL4.filter fun L => decide ({lo} ≤ L ∧ L ≤ {hi})).all rescanW = true := by {tac}',
                      f'  intro L hL h1 h2',
                      f'  exact (List.all_eq_true.mp h) L (List.mem_filter.mpr ⟨hL, by simp [h1, h2]⟩)']
        lines += ['', 'end Erdos10.E2.BPSW', '']
        open(os.path.join(OUT, f'{name}.lean'), 'w').write('\n'.join(lines))
        prev = f'E2.S58.{name}'
    ends.append(prev)
# the piece-combination lemma
open(os.path.join(OUT, 'Util.lean'), 'w').write('\n'.join([
    'import E2.SparseFinal', '', 'namespace Erdos10.E2.BPSW', '',
    'theorem drop_step {α : Type*} (P : α → Prop) (l : List α) (s d : ℕ)',
    '    (h1 : ∀ x ∈ (l.drop s).take d, P x) (h2 : ∀ x ∈ l.drop (s + d), P x) : ∀ x ∈ l.drop s, P x := by',
    '  intro x hx',
    '  rw [← List.take_append_drop d (l.drop s), List.mem_append] at hx',
    '  rcases hx with hx | hx',
    '  · exact h1 x hx',
    '  · rw [List.drop_drop] at hx',
    '    exact h2 x (by first | exact hx | rwa [Nat.add_comm] at hx)', '',
    'end Erdos10.E2.BPSW', '']))
# witness chunks, cut into pieces, on 3 chains balanced by cost
wmods = []
for i, (a, b) in enumerate(chunks):
    rs = [r for r in recs if a <= r['L'] <= b]
    pieces = []; cur = 0; w = 0.0; start = 0
    for k, r in enumerate(rs):
        c = (r['L'] / 6000.0) ** 2
        if k > start and (w + c > BUDGET or k - start >= MAXPIECE):
            pieces.append((start, k - start)); start = k; w = 0.0
        w += c
    pieces.append((start, len(rs) - start))
    cost = sum(7.5 * (r['L'] / 6000.0) ** 2.4 for r in rs)
    wmods.append((i, len(rs), pieces, cost))
wchains = [[], [], []]; loads = [0.0, 0.0, 0.0]
for wm in sorted(wmods, key=lambda x: -x[3]):
    k = loads.index(min(loads)); wchains[k].append(wm); loads[k] += wm[3]
# each chunk becomes several modules (a fresh process per module bounds the memory left over from earlier
# pieces): group modules W{i}_{g} with module weight <= MODW, then W{i} combines them
MODW = 6.0
MAXPIECES = 20
nmods = 0
for ch in wchains:
    prev = 'E2.S58.Util'
    for (i, n, pieces, cost) in ch:
        rs = [r for r in recs if chunks[i][0] <= r['L'] <= chunks[i][1]]
        def pw(p):
            s0, d = p
            return sum((r['L'] / 6000.0) ** 2 for r in rs[s0:s0 + d])
        groups = []; cur = []; w = 0.0
        for p in pieces:
            if cur and (w + pw(p) > MODW or len(cur) >= MAXPIECES):
                groups.append(cur); cur = []; w = 0.0
            cur.append(p); w += pw(p)
        groups.append(cur)
        tac = 'sorry' if STUB else 'decide +kernel'
        j = 0
        for g, grp in enumerate(groups):
            name = f'W{i}_{g}'
            lines = [f'import {prev}', '', 'namespace Erdos10.E2.BPSW', '']
            for (s0, d) in grp:
                lines += ['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
                          f'theorem wit{i}_{j} : ∀ x ∈ (tab{i}.drop {s0}).take {d}, okEntry x = true := by {tac}', '']
                j += 1
            lines += ['end Erdos10.E2.BPSW', '']
            open(os.path.join(OUT, f'{name}.lean'), 'w').write('\n'.join(lines))
            prev = f'E2.S58.{name}'
            nmods += 1
        name = f'W{i}'
        lines = [f'import {prev}', '', 'namespace Erdos10.E2.BPSW', '']
        lines += ['set_option maxRecDepth 100000 in',
                  f'theorem wit{i}_end : ∀ x ∈ tab{i}.drop {n}, okEntry x = true := by decide +kernel', '']
        lines += [f'theorem wit{i} : ∀ x ∈ tab{i}, okEntry x = true := by']
        prevh = f'wit{i}_end'
        for jj in range(len(pieces) - 1, -1, -1):
            s0, d = pieces[jj]
            lines += [f'  have h{jj} : ∀ x ∈ tab{i}.drop {s0}, okEntry x = true :=',
                      f'    drop_step _ tab{i} {s0} {d} wit{i}_{jj} (by simpa using {prevh})']
            prevh = f'h{jj}'
        lines += [f'  simpa using {prevh}', '', 'end Erdos10.E2.BPSW', '']
        open(os.path.join(OUT, f'{name}.lean'), 'w').write('\n'.join(lines))
        prev = f'E2.S58.{name}'
        nmods += 1
    ends.append(prev)
json.dump({'ends': ends, 'rz': rz, 'rw': rw, 'nW': len(chunks)}, open(os.path.join(HERE, 'meta.json'), 'w'))
print('ends', ends, 'W chain loads (h)', [round(l / 3600, 2) for l in loads],
      'pieces', sum(len(p) for (_, _, p, _) in wmods), 'W modules', nmods)
