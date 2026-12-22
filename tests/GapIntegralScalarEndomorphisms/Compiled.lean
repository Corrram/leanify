import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integer scalar actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralScalarEndomorphisms/article.tex --lean tests/GapIntegralScalarEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralScalarEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralScalarEndomorphisms "article.tex" "fnv1a64:4c1c657ce7e74520" with GapIntegralScalarEndomorphisms.vocabulary
