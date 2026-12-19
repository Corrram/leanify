import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preservation of a maximal element by a grading.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradingMaxPreservation/article.tex --lean tests/GapGradingMaxPreservation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradingMaxPreservation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradingMaxPreservation "article.tex" "fnv1a64:9d5e5f54cf1ba8fc" with GapGradingMaxPreservation.vocabulary
