import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Epimorphisms and pushouts.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutCoconeCancellations/article.tex --lean tests/GapPushoutCoconeCancellations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutCoconeCancellations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutCoconeCancellations "article.tex" "fnv1a64:90c9b937b85d9a1b" with GapPushoutCoconeCancellations.vocabulary
