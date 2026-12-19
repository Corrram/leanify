import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatible elements of a direct system of rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoherentRingPoints/article.tex --lean tests/GapCoherentRingPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoherentRingPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoherentRingPoints "article.tex" "fnv1a64:4d2aed9008a4344b" with GapCoherentRingPoints.vocabulary
