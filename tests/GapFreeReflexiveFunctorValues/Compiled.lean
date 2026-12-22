import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of the lift from a reflexive quiver on generating objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeReflexiveFunctorValues/article.tex --lean tests/GapFreeReflexiveFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeReflexiveFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeReflexiveFunctorValues "article.tex" "fnv1a64:eb9707d5f26a439f" with GapFreeReflexiveFunctorValues.vocabulary
