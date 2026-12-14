"""Check both R1 obligations on top of the completed standalone proof, without any statement module."""
from hashlib import sha256
from pathlib import Path
import sys

raw = Path(sys.argv[1]).read_bytes()
if sha256(raw).hexdigest() != '929f37b444882d513523d2204a73f47c659b4f65dece6ee3c179bf229c533930':
    sys.exit('wrong R1 input')
src = raw.decode().replace('import OMAStatements.S_wp_szpiro_s_conjecture', 'import Mathlib\nimport Root')
# Keep the original reduction's private semistable lemma available in this module.
src += """
namespace OMA.R_wp_szpiro_s_conjecture_R1

theorem semistable_checked : H1 := by
  intro ε hε
  obtain ⟨C, hp, h⟩ := OMA.S_wp_szpiro_s_conjecture.main ε hε
  refine ⟨C, hp, fun W hd _ _ hm hs => ?_⟩
  rw [← semistable_conductor_eq_radical W hs]
  exact h W hd hm

theorem additive_checked : H2 := by
  intro ε hε
  obtain ⟨C, hp, h⟩ := OMA.S_wp_szpiro_s_conjecture.main ε hε
  exact ⟨C, hp, fun W hd _ _ hm _ _ => h W hd hm⟩

example : type_of% @OMA.S_wp_szpiro_s_conjecture.main :=
  main semistable_checked additive_checked

#print axioms semistable_checked
#print axioms additive_checked
#print axioms main

end OMA.R_wp_szpiro_s_conjecture_R1
"""
print(src)
