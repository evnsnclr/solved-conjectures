from pathlib import Path
import sys
p=Path('scripts/DependencyReplay.lean').read_text()
p=p.replace('A targeted Lean 4 audit for the public Erdős #364 project.', 'Tarski experiment. Adapted from scripts/DependencyReplay.lean for 4.33.1.')
p=p.replace('Lean.Kernel.Environment.replay','Lean.Environment.replay')
p=p.replace('  let empty := (← mkEmptyEnvironment 0).toKernelEnv','  let sourceEnv ← mkEmptyEnvironment 0\n  let empty := sourceEnv.toKernelEnv')
p=p.replace('  let result ← empty.replay c.decls','  let result := (← sourceEnv.replay c.decls).toKernelEnv')
Path(sys.argv[1]).write_text(p)
