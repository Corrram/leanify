import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Characters of a monoid with cyclic unit group.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclicUnitCharacters/article.tex --lean tests/GapCyclicUnitCharacters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclicUnitCharacters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclicUnitCharacters "article.tex" "fnv1a64:b1a0324505beb674" with GapCyclicUnitCharacters.vocabulary
