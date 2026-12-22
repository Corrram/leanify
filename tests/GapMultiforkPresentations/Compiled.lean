import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presenting multiforks.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultiforkPresentations/article.tex --lean tests/GapMultiforkPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultiforkPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultiforkPresentations "article.tex" "fnv1a64:dfb37dc352082aed" with GapMultiforkPresentations.vocabulary
