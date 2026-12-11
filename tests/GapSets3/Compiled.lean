import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Entries of the field types added from the ledger (round 3, segment A): constant, finite-to-one and Northcott maps, inverses of maps on sets, extrema on a set, the kernel image of a set, the join of a relation, the coequalizer relation of two maps, codes of encodable and denumerable sets, transpositions and piecewise maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapSets3/article.tex --lean tests/GapSets3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSets3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSets3 "article.tex" "fnv1a64:8f1c07adeeba4043" with GapSets3.vocabulary
