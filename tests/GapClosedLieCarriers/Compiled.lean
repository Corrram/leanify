import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lie spans and nonunital algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedLieCarriers/article.tex --lean tests/GapClosedLieCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedLieCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedLieCarriers "article.tex" "fnv1a64:78a9c961189be58e" with GapClosedLieCarriers.vocabulary
