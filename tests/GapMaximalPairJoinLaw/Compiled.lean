import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Distinct maximal elements below a common element in a Jordan–Hölder lattice have that element as their join.
Regenerate the pin with

    lake exe leanify prepare tests/GapMaximalPairJoinLaw/article.tex --lean tests/GapMaximalPairJoinLaw/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMaximalPairJoinLaw.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMaximalPairJoinLaw "article.tex" "fnv1a64:0fd1d7833749e7cc" with GapMaximalPairJoinLaw.vocabulary
