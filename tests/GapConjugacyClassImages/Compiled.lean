import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugacy classes under maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapConjugacyClassImages/article.tex --lean tests/GapConjugacyClassImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConjugacyClassImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConjugacyClassImages "article.tex" "fnv1a64:188673a40b4c7c9a" with GapConjugacyClassImages.vocabulary
