import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partially defined linear maps, said by the map and its domain (stage `devices`, 2026-12): the kernel, closable operators, the closure and the adjoint of an unbounded operator with their domains.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA7/article.tex --lean tests/GapDeviceVA7/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA7.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA7 "article.tex" "fnv1a64:55e8360954b85d3f" with GapDeviceVA7.vocabulary
