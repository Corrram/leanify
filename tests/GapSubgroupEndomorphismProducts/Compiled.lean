import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication of endomorphisms at the identity coset.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubgroupEndomorphismProducts/article.tex --lean tests/GapSubgroupEndomorphismProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubgroupEndomorphismProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubgroupEndomorphismProducts "article.tex" "fnv1a64:f747f62e0a78cccf" with GapSubgroupEndomorphismProducts.vocabulary
