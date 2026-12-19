import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoint cochains and gradings.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointCochains/article.tex --lean tests/GapAdjointCochains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointCochains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointCochains "article.tex" "fnv1a64:d80b67c2b9fd5851" with GapAdjointCochains.vocabulary
