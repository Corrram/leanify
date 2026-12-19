import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Parenthesized word evaluations.
Regenerate the pin with

    lake exe leanify prepare tests/GapMagmaWordRecursions/article.tex --lean tests/GapMagmaWordRecursions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMagmaWordRecursions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMagmaWordRecursions "article.tex" "fnv1a64:c8cee5711f8fc5ba" with GapMagmaWordRecursions.vocabulary
