import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks of types.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypePullbackCones/article.tex --lean tests/GapTypePullbackCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypePullbackCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypePullbackCones "article.tex" "fnv1a64:d2bdfd010752fe30" with GapTypePullbackCones.vocabulary
