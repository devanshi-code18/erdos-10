import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
meta = json.load(open(os.path.join(HERE, 'meta.json')))
ends = meta['ends']; rz = meta['rz']; rw = meta['rw']; nW = meta['nW']
L = []
L += [f'import {e}' for e in ends]
L += ['', '/-!', '# Theorem 5.8 `thm:comp-sparse`: the BPSW witnesses and the distribution of `z(L)`, `w(L)`', '',
      'For every `3 ≤ L ≤ 6000` (one table entry `(L, jz, jw)` per length, `z_L = #jz`, `w_L = #jw + 2`):',
      'an `L`-bit BPSW probable prime with exactly `z_L` zeros, resp. `w_L` ones, exists, and every `L`-bit',
      'number with fewer zeros, resp. fewer ones, is composite (rigorous: Lucas–Lehmer, Fermat numbers, a prime',
      'factor below `3000` or a failed base-3 Fermat test). The `z_L` are `0` for 19 lengths, `1` for 5200,',
      '`2` for 779; the `w_L` are `2` for 4, `3` for 5173, `4` for 821.', '',
      'Witness checks: `decide +kernel` (24 chunks). Rescans: `native_decide` (18 chunks; about 2.9 + 3.0 h',
      'interpreted, against an estimated 70 h for kernel reduction).', '-/', '',
      'namespace Erdos10.E2.BPSW', '', 'open Erdos10.E2.Weight Erdos10.E2.Sparse', '']
alts = ' | '.join(['h'] * nW)
tries = ' | '.join(f'exact wit{i} x h' for i in range(nW))
wl = ['theorem wit_all : ∀ x ∈ tabAll, okEntry x = true := by', '  intro x hx', '  unfold tabAll at hx']
for i in range(nW - 1, 0, -1):
    wl += ['  rcases List.mem_append.mp hx with hx | h', f'  swap', f'  · exact wit{i} x h']
wl += ['  exact wit0 x hx', '']
L += wl
L += ['set_option maxRecDepth 100000 in',
      'theorem cover : tabAll.map (·.1) = List.range\' 3 5998 := by decide +kernel', '',
      'set_option maxRecDepth 100000 in',
      'theorem notM : ∀ x ∈ tabAll, x.2.1.length ≠ 0 → x.1 ∉ S19 := by decide +kernel', '',
      'set_option maxRecDepth 100000 in',
      'theorem notF : ∀ x ∈ tabAll, x.2.2.length ≠ 0 → ¬ (x.1 = 3 ∨ x.1 = 5 ∨ x.1 = 9 ∨ x.1 = 17) := by',
      '  decide +kernel', '']
for k, c in [(0, 19), (1, 5200), (2, 779)]:
    L += ['set_option maxRecDepth 100000 in',
          f'theorem zcount{k} : (tabAll.filter fun x => x.2.1.length == {k}).length = {c} := by decide +kernel', '']
for k, c in [(0, 4), (1, 5173), (2, 821)]:
    L += ['set_option maxRecDepth 100000 in',
          f'theorem wcount{k} : (tabAll.filter fun x => x.2.2.length == {k}).length = {c} := by decide +kernel', '']
L += ['theorem L_range (x : ℕ × List ℕ × List ℕ) (hx : x ∈ tabAll) : 3 ≤ x.1 ∧ x.1 ≤ 6000 := by',
      '  have : x.1 ∈ tabAll.map (·.1) := List.mem_map_of_mem hx',
      '  rw [cover, List.mem_range\'_1] at this',
      '  omega', '']
def cases(name, lst, parts):
    out = [f'theorem {name}_all : ∀ L ∈ {lst}, {"rescanZ" if name=="rz" else "rescanW"} L = true := by',
           '  intro L hL',
           f'  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL',
           '  have hr := L_range x (List.mem_filter.mp hx).1',
           f'  rcases (show ' + ' ∨ '.join(f'({lo} ≤ x.1 ∧ x.1 ≤ {hi})' for (_, _, lo, hi) in parts) + ' by omega) with ' +
           ' | '.join(['⟨h1, h2⟩'] * len(parts)) + ' <;> first | ' +
           ' | '.join(f'exact {name}{i} x.1 hL h1 h2' for (_, i, _, _) in parts), '']
    return out
L += cases('rz', 'zL2', rz)
L += cases('rw', 'wL4', rw)
L += ['/-- **Theorem 5.8.** -/',
      'theorem sparse58 : tabAll.map (·.1) = List.range\' 3 5998 ∧',
      '    (∀ x ∈ tabAll,',
      '      ((∃ n, 2 ^ (x.1 - 1) ≤ n ∧ n < 2 ^ x.1 ∧ x.1 - wt n = x.2.1.length ∧ bpsw n = true) ∧',
      '        (∀ n, 2 ^ (x.1 - 1) ≤ n → n < 2 ^ x.1 → x.1 - wt n < x.2.1.length → ¬ n.Prime)) ∧',
      '      ((∃ n, 2 ^ (x.1 - 1) ≤ n ∧ n < 2 ^ x.1 ∧ wt n = x.2.2.length + 2 ∧ bpsw n = true) ∧',
      '        (∀ n, 2 ^ (x.1 - 1) ≤ n → n < 2 ^ x.1 → wt n < x.2.2.length + 2 → ¬ n.Prime))) ∧',
      '    (tabAll.filter fun x => x.2.1.length == 0).length = 19 ∧',
      '    (tabAll.filter fun x => x.2.1.length == 1).length = 5200 ∧',
      '    (tabAll.filter fun x => x.2.1.length == 2).length = 779 ∧',
      '    (tabAll.filter fun x => x.2.2.length == 0).length = 4 ∧',
      '    (tabAll.filter fun x => x.2.2.length == 1).length = 5173 ∧',
      '    (tabAll.filter fun x => x.2.2.length == 2).length = 821 := by',
      '  refine ⟨cover, ?_, zcount0, zcount1, zcount2, wcount0, wcount1, wcount2⟩',
      '  intro x hx',
      '  obtain ⟨L, jz, jw⟩ := x',
      '  have hr := L_range _ hx',
      '  have hok := wit_all _ hx',
      '  refine ⟨zbound L jz jw hr.1 hr.2 hok (notM _ hx) (fun h2 => rz_all L ?_),',
      '    wbound L jz jw hr.1 hr.2 hok (notF _ hx) (fun h2 => rw_all L ?_)⟩',
      '  · exact List.mem_map.mpr ⟨(L, jz, jw), List.mem_filter.mpr ⟨hx, by simp [h2]⟩, rfl⟩',
      '  · exact List.mem_map.mpr ⟨(L, jz, jw), List.mem_filter.mpr ⟨hx, by simp [h2]⟩, rfl⟩', '',
      '/-- Every length `3 ≤ L ≤ 6000` has an `L`-bit BPSW probable prime with at most two zeros and one',
      'with at most four ones. -/',
      'theorem sparse_witnesses (L : ℕ) (h3 : 3 ≤ L) (h6 : L ≤ 6000) :',
      '    (∃ n, 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L ∧ L - wt n ≤ 2 ∧ bpsw n = true) ∧',
      '    (∃ n, 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L ∧ wt n ≤ 4 ∧ bpsw n = true) := by',
      '  have hL : L ∈ tabAll.map (·.1) := by rw [cover, List.mem_range\'_1]; omega',
      '  obtain ⟨⟨L\', jz, jw⟩, hx, hLL⟩ := List.mem_map.mp hL',
      '  simp only at hLL',
      '  subst hLL',
      '  have hok := wit_all _ hx',
      '  have h := (sparse58.2.1 _ hx)',
      '  dsimp only at h',
      '  simp only [okEntry, okZ, okW, Bool.and_eq_true, decide_eq_true_eq] at hok',
      '  obtain ⟨⟨⟨⟨hpz, -⟩, -⟩, -⟩, ⟨⟨⟨hpw, -⟩, -⟩, -⟩⟩ := hok',
      '  have hz := (wt_zNum _ jz hpz).2',
      '  have hw := (wt_wNum _ (by omega) jw hpw).2',
      '  obtain ⟨⟨n, h1, h2, h3, h4⟩, -⟩ := h.1',
      '  obtain ⟨⟨m, k1, k2, k3, k4⟩, -⟩ := h.2',
      '  exact ⟨⟨n, h1, h2, by omega, h4⟩, ⟨m, k1, k2, by omega, k4⟩⟩', '',
      'end Erdos10.E2.BPSW', '']
open(os.path.join(REPO, 'E2', 'S58', 'Final.lean'), 'w').write('\n'.join(L))
