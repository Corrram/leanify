import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary machine encoding.
Regenerate the pin with

    lake exe leanify prepare tests/GapMachineEncodingSteps/article.tex --lean tests/GapMachineEncodingSteps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMachineEncodingSteps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMachineEncodingSteps "article.tex" "fnv1a64:d7066f0f365a05bb" with GapMachineEncodingSteps.vocabulary
