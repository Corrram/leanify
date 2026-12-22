import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying cocone of a lifted coalgebra colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadColimitLiftValues/article.tex --lean tests/GapComonadColimitLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadColimitLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadColimitLiftValues "article.tex" "fnv1a64:0a5b2184d1466348" with GapComonadColimitLiftValues.vocabulary
