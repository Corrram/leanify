import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure square of a morphism in the total category of colimit presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationTotalSquare/article.tex --lean tests/GapPresentationTotalSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationTotalSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationTotalSquare "article.tex" "fnv1a64:aad676f6663fddea" with GapPresentationTotalSquare.vocabulary
