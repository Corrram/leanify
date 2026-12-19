import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite supports.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactSupportPresentations/article.tex --lean tests/GapExactSupportPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactSupportPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactSupportPresentations "article.tex" "fnv1a64:4b3995d5b0f6ec5a" with GapExactSupportPresentations.vocabulary
