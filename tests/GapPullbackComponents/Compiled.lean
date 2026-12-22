import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images in the base category.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackComponents/article.tex --lean tests/GapPullbackComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackComponents "article.tex" "fnv1a64:cbceb2e2cb25ad2e" with GapPullbackComponents.vocabulary
