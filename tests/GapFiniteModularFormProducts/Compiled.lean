import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite products of modular forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteModularFormProducts/article.tex --lean tests/GapFiniteModularFormProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteModularFormProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteModularFormProducts "article.tex" "fnv1a64:3b3c1f44b173cba3" with GapFiniteModularFormProducts.vocabulary
