import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connected colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapConnectedSingletonColimits/article.tex --lean tests/GapConnectedSingletonColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConnectedSingletonColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConnectedSingletonColimits "article.tex" "fnv1a64:570a97348079a3bf" with GapConnectedSingletonColimits.vocabulary
