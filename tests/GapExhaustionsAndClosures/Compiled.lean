import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exhaustion and closure identities.
Regenerate the pin with

    lake exe leanify prepare tests/GapExhaustionsAndClosures/article.tex --lean tests/GapExhaustionsAndClosures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExhaustionsAndClosures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExhaustionsAndClosures "article.tex" "fnv1a64:4502e995167077c4" with GapExhaustionsAndClosures.vocabulary
