import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Odd and even Hurwitz transform symmetries.
Regenerate the pin with

    lake exe leanify prepare tests/GapHurwitzTransformSymmetries/article.tex --lean tests/GapHurwitzTransformSymmetries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHurwitzTransformSymmetries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHurwitzTransformSymmetries "article.tex" "fnv1a64:ee9179c8cf1683ce" with GapHurwitzTransformSymmetries.vocabulary
