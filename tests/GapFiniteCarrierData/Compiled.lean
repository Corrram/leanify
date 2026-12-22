import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Carriers of groups and ordered structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteCarrierData/article.tex --lean tests/GapFiniteCarrierData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteCarrierData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteCarrierData "article.tex" "fnv1a64:6d7360af458220d8" with GapFiniteCarrierData.vocabulary
