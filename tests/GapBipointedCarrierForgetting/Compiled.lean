import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting distinctness preserves the underlying set.
Regenerate the pin with

    lake exe leanify prepare tests/GapBipointedCarrierForgetting/article.tex --lean tests/GapBipointedCarrierForgetting/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBipointedCarrierForgetting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBipointedCarrierForgetting "article.tex" "fnv1a64:58a1f7f658f21639" with GapBipointedCarrierForgetting.vocabulary
