import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through the middle object of a composite cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeCoverFactorizations/article.tex --lean tests/GapCompositeCoverFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeCoverFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeCoverFactorizations "article.tex" "fnv1a64:d8fc37c9b7a5334c" with GapCompositeCoverFactorizations.vocabulary
