import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An arrow descending through an effective epimorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveEpiDescent/article.tex --lean tests/GapEffectiveEpiDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveEpiDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveEpiDescent "article.tex" "fnv1a64:090bcf49962ffd3c" with GapEffectiveEpiDescent.vocabulary
