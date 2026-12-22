import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the reflection unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflectiveNaturalityComponent/article.tex --lean tests/GapReflectiveNaturalityComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflectiveNaturalityComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflectiveNaturalityComponent "article.tex" "fnv1a64:629609c0d6ebf811" with GapReflectiveNaturalityComponent.vocabulary
