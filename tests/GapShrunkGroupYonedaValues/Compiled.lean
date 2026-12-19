import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction in the small group valued Yoneda embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkGroupYonedaValues/article.tex --lean tests/GapShrunkGroupYonedaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkGroupYonedaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkGroupYonedaValues "article.tex" "fnv1a64:f4bf4565c42d49d8" with GapShrunkGroupYonedaValues.vocabulary
