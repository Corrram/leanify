import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection of the two variable pullback comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorPullbackLeg/article.tex --lean tests/GapBifunctorPullbackLeg/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorPullbackLeg.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorPullbackLeg "article.tex" "fnv1a64:da1c6b5db19fb90c" with GapBifunctorPullbackLeg.vocabulary
