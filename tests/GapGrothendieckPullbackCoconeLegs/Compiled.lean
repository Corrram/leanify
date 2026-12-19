import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A pullback colimit in a Grothendieck abelian category.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckPullbackCoconeLegs/article.tex --lean tests/GapGrothendieckPullbackCoconeLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckPullbackCoconeLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckPullbackCoconeLegs "article.tex" "fnv1a64:ce7d04b2f06e0a0b" with GapGrothendieckPullbackCoconeLegs.vocabulary
