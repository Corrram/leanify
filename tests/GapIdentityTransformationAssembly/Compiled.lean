import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Assembling identity transformations on a sum of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdentityTransformationAssembly/article.tex --lean tests/GapIdentityTransformationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdentityTransformationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdentityTransformationAssembly "article.tex" "fnv1a64:269e7dbd629a4547" with GapIdentityTransformationAssembly.vocabulary
