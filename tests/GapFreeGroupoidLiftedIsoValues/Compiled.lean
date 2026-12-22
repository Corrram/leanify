import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of an isomorphism lifted to the free groupoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidLiftedIsoValues/article.tex --lean tests/GapFreeGroupoidLiftedIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidLiftedIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidLiftedIsoValues "article.tex" "fnv1a64:ddad42412988c6a7" with GapFreeGroupoidLiftedIsoValues.vocabulary
