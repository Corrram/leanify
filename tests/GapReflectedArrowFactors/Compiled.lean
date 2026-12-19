import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring an arrow through a reflection.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflectedArrowFactors/article.tex --lean tests/GapReflectedArrowFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflectedArrowFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflectedArrowFactors "article.tex" "fnv1a64:3c3c6426475af352" with GapReflectedArrowFactors.vocabulary
