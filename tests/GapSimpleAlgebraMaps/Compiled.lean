import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps from a simple algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimpleAlgebraMaps/article.tex --lean tests/GapSimpleAlgebraMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimpleAlgebraMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimpleAlgebraMaps "article.tex" "fnv1a64:28b86eeb73cab931" with GapSimpleAlgebraMaps.vocabulary
