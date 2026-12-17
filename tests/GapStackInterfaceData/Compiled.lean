import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Input and output alphabets of stack machines.
Regenerate the pin with

    lake exe leanify prepare tests/GapStackInterfaceData/article.tex --lean tests/GapStackInterfaceData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStackInterfaceData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStackInterfaceData "article.tex" "fnv1a64:bc7919e58fb78049" with GapStackInterfaceData.vocabulary
