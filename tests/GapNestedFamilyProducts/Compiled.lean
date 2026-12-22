import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and coproducts indexed by dependent pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedFamilyProducts/article.tex --lean tests/GapNestedFamilyProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedFamilyProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedFamilyProducts "article.tex" "fnv1a64:0b712bb83b8d92f8" with GapNestedFamilyProducts.vocabulary
