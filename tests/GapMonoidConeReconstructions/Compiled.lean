import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting limits of monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidConeReconstructions/article.tex --lean tests/GapMonoidConeReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidConeReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidConeReconstructions "article.tex" "fnv1a64:9dc58645e623da35" with GapMonoidConeReconstructions.vocabulary
