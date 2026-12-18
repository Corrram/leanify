import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Positions in finite enumerations.
Regenerate the pin with

    lake exe leanify prepare tests/GapListEnumerations/article.tex --lean tests/GapListEnumerations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListEnumerations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListEnumerations "article.tex" "fnv1a64:3446456b8bd1ea1f" with GapListEnumerations.vocabulary
