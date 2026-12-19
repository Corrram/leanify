import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dold and Kan reconstruction for retracts.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoldKanRetracts/article.tex --lean tests/GapDoldKanRetracts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoldKanRetracts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoldKanRetracts "article.tex" "fnv1a64:3b37117eb695bb56" with GapDoldKanRetracts.vocabulary
