import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, 2026-12-09, batch QN checkpoint 1): the Giry monad, invariant and ergodic measures of group actions, fundamental domains, characteristic functions, gaussian measures and processes, moments, densities, chosen measures (finite equivalents, summands of s-finite measures, Haar), and lists and multisets (sorting, shortlex order, codes).
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceQN1/article.tex --lean tests/GapDeviceQN1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceQN1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceQN1 "article.tex" "fnv1a64:176486998786ce58" with GapDeviceQN1.vocabulary
