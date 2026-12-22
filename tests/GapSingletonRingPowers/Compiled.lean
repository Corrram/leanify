import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation in a singleton power of a ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonRingPowers/article.tex --lean tests/GapSingletonRingPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonRingPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonRingPowers "article.tex" "fnv1a64:e1e82119a3af2237" with GapSingletonRingPowers.vocabulary
