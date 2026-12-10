"""Concatenate CubicQuintic/*.lean into CubicQuinticAll.lean for the Lean web editor."""
import re
order = ['Basic', 'Energy', 'Weierstrass', 'Discriminant', 'RationalChart', 'CubicDuffing']
out = ["/-\nCubicQuinticLean — all files in one, for https://live.lean-lang.org\n"
       "(paste the whole file; it is generated from CubicQuintic/*.lean by scripts/make_single_file.py)\n-/\nimport Mathlib\n"]
for o in order:
    s = open(f'CubicQuintic/{o}.lean').read()
    s = re.sub(r'^/-\nCopyright.*?-/\n', '', s, flags=re.S)
    s = re.sub(r'^import .*\n', '', s, flags=re.M)
    out.append(f"\n-- ===== CubicQuintic/{o}.lean =====\n" + s.strip() + "\n")
open('CubicQuinticAll.lean', 'w').write('\n'.join(out))
