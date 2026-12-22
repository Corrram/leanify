import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity of modifications between oplax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxModificationIdentityValues/article.tex --lean tests/GapOplaxModificationIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxModificationIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxModificationIdentityValues "article.tex" "fnv1a64:023450fb1eeb8836" with GapOplaxModificationIdentityValues.vocabulary
