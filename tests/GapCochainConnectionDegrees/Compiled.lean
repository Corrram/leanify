import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connected complexes and iterated cones.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainConnectionDegrees/article.tex --lean tests/GapCochainConnectionDegrees/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainConnectionDegrees.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainConnectionDegrees "article.tex" "fnv1a64:f20f51b3cfb88fc7" with GapCochainConnectionDegrees.vocabulary
