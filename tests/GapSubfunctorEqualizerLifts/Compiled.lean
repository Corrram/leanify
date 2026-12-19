import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a subfunctor equalizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubfunctorEqualizerLifts/article.tex --lean tests/GapSubfunctorEqualizerLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubfunctorEqualizerLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubfunctorEqualizerLifts "article.tex" "fnv1a64:04a9c6a9db09650c" with GapSubfunctorEqualizerLifts.vocabulary
