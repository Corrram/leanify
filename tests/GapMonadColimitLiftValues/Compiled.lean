import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying cocone of a lifted algebra colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadColimitLiftValues/article.tex --lean tests/GapMonadColimitLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadColimitLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadColimitLiftValues "article.tex" "fnv1a64:68e25cd15b4324f2" with GapMonadColimitLiftValues.vocabulary
