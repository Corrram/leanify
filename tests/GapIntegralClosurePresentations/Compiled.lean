import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates and integral closures.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralClosurePresentations/article.tex --lean tests/GapIntegralClosurePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralClosurePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralClosurePresentations "article.tex" "fnv1a64:3039d4f4dfcdf320" with GapIntegralClosurePresentations.vocabulary
