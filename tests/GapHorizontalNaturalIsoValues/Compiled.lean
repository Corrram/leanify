import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward map of a horizontal composite of natural isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapHorizontalNaturalIsoValues/article.tex --lean tests/GapHorizontalNaturalIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHorizontalNaturalIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHorizontalNaturalIsoValues "article.tex" "fnv1a64:e458e9aff9636f3e" with GapHorizontalNaturalIsoValues.vocabulary
