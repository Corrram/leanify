import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indices in the pullback of a right covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightCoverPullbackIndexValues/article.tex --lean tests/GapRightCoverPullbackIndexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightCoverPullbackIndexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightCoverPullbackIndexValues "article.tex" "fnv1a64:3afc688b9ba8059f" with GapRightCoverPullbackIndexValues.vocabulary
