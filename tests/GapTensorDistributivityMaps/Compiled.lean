import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Distributing tensor products over coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorDistributivityMaps/article.tex --lean tests/GapTensorDistributivityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorDistributivityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorDistributivityMaps "article.tex" "fnv1a64:325a8d61dbf6efdc" with GapTensorDistributivityMaps.vocabulary
