import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exactness for a Mayer--Vietoris square.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisExactness/article.tex --lean tests/GapMayerVietorisExactness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisExactness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisExactness "article.tex" "fnv1a64:270a0cffe37c3270" with GapMayerVietorisExactness.vocabulary
