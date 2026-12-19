import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of subobjects along an isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverTransportComponents/article.tex --lean tests/GapMonoOverTransportComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverTransportComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverTransportComponents "article.tex" "fnv1a64:ff29fbaeab6fe36a" with GapMonoOverTransportComponents.vocabulary
