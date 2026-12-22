import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Yoneda functors for formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalYonedaActions/article.tex --lean tests/GapFormalYonedaActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalYonedaActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalYonedaActions "article.tex" "fnv1a64:3a01b0c73375ecc8" with GapFormalYonedaActions.vocabulary
