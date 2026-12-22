import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjunction of direct and inverse images.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageLatticeConnections/article.tex --lean tests/GapImageLatticeConnections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageLatticeConnections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageLatticeConnections "article.tex" "fnv1a64:f4364c77128c6621" with GapImageLatticeConnections.vocabulary
