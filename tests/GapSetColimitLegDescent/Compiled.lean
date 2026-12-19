import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal descent map on a component of a colimit of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetColimitLegDescent/article.tex --lean tests/GapSetColimitLegDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetColimitLegDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetColimitLegDescent "article.tex" "fnv1a64:309a1f16542d129d" with GapSetColimitLegDescent.vocabulary
