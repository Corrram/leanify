import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar extension on spaces of maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomBaseChanges/article.tex --lean tests/GapHomBaseChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomBaseChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomBaseChanges "article.tex" "fnv1a64:d48c1218c764cd99" with GapHomBaseChanges.vocabulary
