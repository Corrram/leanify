import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoint one-cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenAdjoints/article.tex --lean tests/GapChosenAdjoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenAdjoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenAdjoints "article.tex" "fnv1a64:71be9bd88e5e0e1b" with GapChosenAdjoints.vocabulary
