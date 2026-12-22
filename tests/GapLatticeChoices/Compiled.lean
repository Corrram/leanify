import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Meets and joins for a chosen lattice.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeChoices/article.tex --lean tests/GapLatticeChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeChoices "article.tex" "fnv1a64:7baca5b1f5ab3031" with GapLatticeChoices.vocabulary
