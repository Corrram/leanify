import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Semigroup and magma structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemigroupChoices/article.tex --lean tests/GapSemigroupChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemigroupChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemigroupChoices "article.tex" "fnv1a64:92af9cc78208ea7f" with GapSemigroupChoices.vocabulary
