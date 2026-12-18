import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicity functions and multiset enumerations.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultiplicityLists/article.tex --lean tests/GapMultiplicityLists/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultiplicityLists.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultiplicityLists "article.tex" "fnv1a64:2f7663da5d72aa66" with GapMultiplicityLists.vocabulary
