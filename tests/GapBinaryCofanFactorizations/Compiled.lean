import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a binary cofan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryCofanFactorizations/article.tex --lean tests/GapBinaryCofanFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryCofanFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryCofanFactorizations "article.tex" "fnv1a64:abd1585bc7492ec5" with GapBinaryCofanFactorizations.vocabulary
