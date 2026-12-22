import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rational absolute values and real places.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalPlaces/article.tex --lean tests/GapRationalPlaces/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalPlaces.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalPlaces "article.tex" "fnv1a64:841eee9d01a4101a" with GapRationalPlaces.vocabulary
