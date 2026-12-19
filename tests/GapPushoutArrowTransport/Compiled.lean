import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushout maps under arrow isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutArrowTransport/article.tex --lean tests/GapPushoutArrowTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutArrowTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutArrowTransport "article.tex" "fnv1a64:ac26bf0eb37e002e" with GapPushoutArrowTransport.vocabulary
