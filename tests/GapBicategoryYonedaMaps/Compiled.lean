import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action of the bicategorical Yoneda embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryYonedaMaps/article.tex --lean tests/GapBicategoryYonedaMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryYonedaMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryYonedaMaps "article.tex" "fnv1a64:746e23359ccfe2e4" with GapBicategoryYonedaMaps.vocabulary
