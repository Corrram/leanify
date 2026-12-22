import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translation between group homomorphism fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupFiberTransport/article.tex --lean tests/GapGroupFiberTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupFiberTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupFiberTransport "article.tex" "fnv1a64:0abb93023dbca979" with GapGroupFiberTransport.vocabulary
