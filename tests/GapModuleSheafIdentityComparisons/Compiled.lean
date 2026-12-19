import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity maps of ringed sites.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafIdentityComparisons/article.tex --lean tests/GapModuleSheafIdentityComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafIdentityComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafIdentityComparisons "article.tex" "fnv1a64:863c608267f0d8b4" with GapModuleSheafIdentityComparisons.vocabulary
