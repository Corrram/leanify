import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of a join equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinsOfEquivalencesOnObjects/article.tex --lean tests/GapJoinsOfEquivalencesOnObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinsOfEquivalencesOnObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinsOfEquivalencesOnObjects "article.tex" "fnv1a64:0dcb98885bc8e4d6" with GapJoinsOfEquivalencesOnObjects.vocabulary
