import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the natural isomorphism underlying a comonad isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadNaturalIsoValues/article.tex --lean tests/GapComonadNaturalIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadNaturalIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadNaturalIsoValues "article.tex" "fnv1a64:8a8d090fe5f4e6fd" with GapComonadNaturalIsoValues.vocabulary
