import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normal forms of tensor words.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeTensorNormalForms/article.tex --lean tests/GapFreeTensorNormalForms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeTensorNormalForms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeTensorNormalForms "article.tex" "fnv1a64:99f963ff1908942a" with GapFreeTensorNormalForms.vocabulary
