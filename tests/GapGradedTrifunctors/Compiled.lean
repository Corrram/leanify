import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality for three graded objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTrifunctors/article.tex --lean tests/GapGradedTrifunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTrifunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTrifunctors "article.tex" "fnv1a64:7204d75d83ca12f8" with GapGradedTrifunctors.vocabulary
