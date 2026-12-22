import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of homomorphisms and polynomial lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraicImageRanges/article.tex --lean tests/GapAlgebraicImageRanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraicImageRanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraicImageRanges "article.tex" "fnv1a64:0d974b7ee3f6c66a" with GapAlgebraicImageRanges.vocabulary
