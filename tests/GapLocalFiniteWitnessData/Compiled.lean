import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Witnesses for local finiteness.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalFiniteWitnessData/article.tex --lean tests/GapLocalFiniteWitnessData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalFiniteWitnessData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalFiniteWitnessData "article.tex" "fnv1a64:667484a69634d482" with GapLocalFiniteWitnessData.vocabulary
