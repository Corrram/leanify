import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vanishing of the Mayer Vietoris composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisBiproducts/article.tex --lean tests/GapMayerVietorisBiproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisBiproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisBiproducts "article.tex" "fnv1a64:0ab75193c8e303e4" with GapMayerVietorisBiproducts.vocabulary
