import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifts from the image of a monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSelfImageFactorisationLifts/article.tex --lean tests/GapSelfImageFactorisationLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSelfImageFactorisationLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSelfImageFactorisationLifts "article.tex" "fnv1a64:525ccf17112d6b2a" with GapSelfImageFactorisationLifts.vocabulary
