import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring an arrow through an effective epimorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveEpimorphismFactors/article.tex --lean tests/GapEffectiveEpimorphismFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveEpimorphismFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveEpimorphismFactors "article.tex" "fnv1a64:a813b8b4703183d1" with GapEffectiveEpimorphismFactors.vocabulary
