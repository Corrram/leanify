import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extensions from surjections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSurjectiveExtensionModels/article.tex --lean tests/GapSurjectiveExtensionModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSurjectiveExtensionModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSurjectiveExtensionModels "article.tex" "fnv1a64:797f9b11eca0a29e" with GapSurjectiveExtensionModels.vocabulary
