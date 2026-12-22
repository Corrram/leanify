import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport along equal weights.
Regenerate the pin with

    lake exe leanify prepare tests/GapModularWeightTransport/article.tex --lean tests/GapModularWeightTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModularWeightTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModularWeightTransport "article.tex" "fnv1a64:ace94445286b0578" with GapModularWeightTransport.vocabulary
