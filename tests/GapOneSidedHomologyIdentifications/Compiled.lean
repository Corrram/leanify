import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology with one zero arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneSidedHomologyIdentifications/article.tex --lean tests/GapOneSidedHomologyIdentifications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneSidedHomologyIdentifications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneSidedHomologyIdentifications "article.tex" "fnv1a64:93402e728e9e29f6" with GapOneSidedHomologyIdentifications.vocabulary
