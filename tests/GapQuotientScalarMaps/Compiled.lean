import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar maps over quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientScalarMaps/article.tex --lean tests/GapQuotientScalarMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientScalarMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientScalarMaps "article.tex" "fnv1a64:8932d0306438580b" with GapQuotientScalarMaps.vocabulary
