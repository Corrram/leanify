import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Additivity of a connecting morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafConnectingAdditivity/article.tex --lean tests/GapSheafConnectingAdditivity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafConnectingAdditivity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafConnectingAdditivity "article.tex" "fnv1a64:c5e3ffa72a9bc1ee" with GapSheafConnectingAdditivity.vocabulary
