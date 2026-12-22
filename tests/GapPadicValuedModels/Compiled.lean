import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Valued completions and p-adic numbers.
Regenerate the pin with

    lake exe leanify prepare tests/GapPadicValuedModels/article.tex --lean tests/GapPadicValuedModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPadicValuedModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPadicValuedModels "article.tex" "fnv1a64:6ff5f938f80cd420" with GapPadicValuedModels.vocabulary
