import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks in opposite categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackConeOppositeEquivalences/article.tex --lean tests/GapPullbackConeOppositeEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackConeOppositeEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackConeOppositeEquivalences "article.tex" "fnv1a64:6316394362452686" with GapPullbackConeOppositeEquivalences.vocabulary
