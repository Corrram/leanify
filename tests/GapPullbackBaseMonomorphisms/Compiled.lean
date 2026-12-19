import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks over a monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackBaseMonomorphisms/article.tex --lean tests/GapPullbackBaseMonomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackBaseMonomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackBaseMonomorphisms "article.tex" "fnv1a64:0af9dbe946b70c8f" with GapPullbackBaseMonomorphisms.vocabulary
