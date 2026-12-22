import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Operations on the standard machine alphabet.
Regenerate the pin with

    lake exe leanify prepare tests/GapMachineAlphabetData/article.tex --lean tests/GapMachineAlphabetData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMachineAlphabetData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMachineAlphabetData "article.tex" "fnv1a64:80b6cb0b3248dbdf" with GapMachineAlphabetData.vocabulary
