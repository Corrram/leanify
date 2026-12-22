import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of nested upper truncations.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedUpperTruncations/article.tex --lean tests/GapNestedUpperTruncations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedUpperTruncations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedUpperTruncations "article.tex" "fnv1a64:e11e2284ed8580e3" with GapNestedUpperTruncations.vocabulary
