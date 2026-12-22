import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invertibility of a square isomorphism built componentwise.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareComponentIsomorphismValues/article.tex --lean tests/GapSquareComponentIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareComponentIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareComponentIsomorphismValues "article.tex" "fnv1a64:89148a83f6ba1a4d" with GapSquareComponentIsomorphismValues.vocabulary
