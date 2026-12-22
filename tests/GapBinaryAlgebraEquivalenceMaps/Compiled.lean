import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure arrow associated to a coproduct algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryAlgebraEquivalenceMaps/article.tex --lean tests/GapBinaryAlgebraEquivalenceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryAlgebraEquivalenceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryAlgebraEquivalenceMaps "article.tex" "fnv1a64:081646ef95f77eb3" with GapBinaryAlgebraEquivalenceMaps.vocabulary
