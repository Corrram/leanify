import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monomorphisms and pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackConeCancellations/article.tex --lean tests/GapPullbackConeCancellations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackConeCancellations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackConeCancellations "article.tex" "fnv1a64:33ed91c349d6303d" with GapPullbackConeCancellations.vocabulary
