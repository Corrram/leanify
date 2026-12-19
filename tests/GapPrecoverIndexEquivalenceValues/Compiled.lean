import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The index equivalence of isomorphic covering families.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverIndexEquivalenceValues/article.tex --lean tests/GapPrecoverIndexEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverIndexEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverIndexEquivalenceValues "article.tex" "fnv1a64:4202c7fa37a98e7f" with GapPrecoverIndexEquivalenceValues.vocabulary
