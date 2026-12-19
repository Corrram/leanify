import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps preserving relators.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelatorPreservingMaps/article.tex --lean tests/GapRelatorPreservingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelatorPreservingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelatorPreservingMaps "article.tex" "fnv1a64:7b02a4ef28554365" with GapRelatorPreservingMaps.vocabulary
