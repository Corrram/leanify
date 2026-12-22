import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pulled back family on a sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresievePullbackFamilyValues/article.tex --lean tests/GapPresievePullbackFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresievePullbackFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresievePullbackFamilyValues "article.tex" "fnv1a64:220e3ca04ae280a8" with GapPresievePullbackFamilyValues.vocabulary
