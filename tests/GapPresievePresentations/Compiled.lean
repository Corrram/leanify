import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presieves from families of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresievePresentations/article.tex --lean tests/GapPresievePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresievePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresievePresentations "article.tex" "fnv1a64:043e15c9b8531053" with GapPresievePresentations.vocabulary
