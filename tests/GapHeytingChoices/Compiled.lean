import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Implications and differences in chosen lattices.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeytingChoices/article.tex --lean tests/GapHeytingChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeytingChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeytingChoices "article.tex" "fnv1a64:c4fbddb1aa686958" with GapHeytingChoices.vocabulary
