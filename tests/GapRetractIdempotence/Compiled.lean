import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The idempotent defined by a retraction and its section.
Regenerate the pin with

    lake exe leanify prepare tests/GapRetractIdempotence/article.tex --lean tests/GapRetractIdempotence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRetractIdempotence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRetractIdempotence "article.tex" "fnv1a64:09c345c8d7ce3cc2" with GapRetractIdempotence.vocabulary
