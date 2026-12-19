import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the paired localization equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationsEquivalenceUnitValues/article.tex --lean tests/GapLocalizationsEquivalenceUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationsEquivalenceUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationsEquivalenceUnitValues "article.tex" "fnv1a64:cf72f73af7145981" with GapLocalizationsEquivalenceUnitValues.vocabulary
