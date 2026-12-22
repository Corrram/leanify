import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Saturated submonoids and star subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapSaturationAndStars/article.tex --lean tests/GapSaturationAndStars/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSaturationAndStars.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSaturationAndStars "article.tex" "fnv1a64:bbda803782eba1e4" with GapSaturationAndStars.vocabulary
