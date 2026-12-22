import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Applying exterior powers to vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapExteriorPowerFunctorValues/article.tex --lean tests/GapExteriorPowerFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExteriorPowerFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExteriorPowerFunctorValues "article.tex" "fnv1a64:381c2f4da78300af" with GapExteriorPowerFunctorValues.vocabulary
