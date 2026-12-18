import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differential maps and subobject invariants.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialMaps/article.tex --lean tests/GapDifferentialMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialMaps "article.tex" "fnv1a64:4a9287e8fea1199b" with GapDifferentialMaps.vocabulary
