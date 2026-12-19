import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of a transformation between lax monoidal functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxTensorNaturality/article.tex --lean tests/GapLaxTensorNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxTensorNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxTensorNaturality "article.tex" "fnv1a64:a205763b80241a52" with GapLaxTensorNaturality.vocabulary
