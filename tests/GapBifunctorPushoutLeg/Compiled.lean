import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first inclusion followed by the two variable pushout comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorPushoutLeg/article.tex --lean tests/GapBifunctorPushoutLeg/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorPushoutLeg.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorPushoutLeg "article.tex" "fnv1a64:1dcf4ce1b333a731" with GapBifunctorPushoutLeg.vocabulary
