import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the Yoneda density witness.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaDensityValues/article.tex --lean tests/GapYonedaDensityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaDensityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaDensityValues "article.tex" "fnv1a64:81c77ca69204f61d" with GapYonedaDensityValues.vocabulary
