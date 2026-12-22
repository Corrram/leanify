import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weak equalizer factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakForkLegs/article.tex --lean tests/GapWeakForkLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakForkLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakForkLegs "article.tex" "fnv1a64:297c1b7c2ea6173a" with GapWeakForkLegs.vocabulary
