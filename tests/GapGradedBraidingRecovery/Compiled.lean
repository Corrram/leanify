import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing the braiding of graded objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedBraidingRecovery/article.tex --lean tests/GapGradedBraidingRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedBraidingRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedBraidingRecovery "article.tex" "fnv1a64:d9e9b8322f002b22" with GapGradedBraidingRecovery.vocabulary
