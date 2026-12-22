import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality on a kernel of an arrow in a specified class.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelSubcategoryImage/article.tex --lean tests/GapKernelSubcategoryImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelSubcategoryImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelSubcategoryImage "article.tex" "fnv1a64:52abf6fab6192426" with GapKernelSubcategoryImage.vocabulary
