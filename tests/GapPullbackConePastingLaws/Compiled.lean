import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback pasting laws.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackConePastingLaws/article.tex --lean tests/GapPullbackConePastingLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackConePastingLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackConePastingLaws "article.tex" "fnv1a64:3e900f629bd642d7" with GapPullbackConePastingLaws.vocabulary
