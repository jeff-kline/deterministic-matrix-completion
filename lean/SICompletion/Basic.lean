module

public import Mathlib
public import MCThreshold.Growth
public import MCThreshold.Certificate

/-!
# Shared imports for the formalization of
"The sharp threshold for nuclear-norm completion of strongly incoherent matrices".

Every file in `SICompletion/` is a module: it starts with `module`, imports with `public import`, and wraps
its declarations in `@[expose] public section` … `end`.
-/

@[expose] public section

namespace SICompletion

/-- Setup check: a lemma of the pinned library is available, and the axiom report has an entry. -/
theorem setup_check : MCThreshold.opNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 :=
  MCThreshold.gr_opNorm_zero

end SICompletion

end
