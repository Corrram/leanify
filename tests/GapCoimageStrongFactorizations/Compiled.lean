import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a morphism through the coimage.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoimageStrongFactorizations/article.tex --lean tests/GapCoimageStrongFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoimageStrongFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoimageStrongFactorizations "article.tex" "fnv1a64:a30438c5e215ee11" with GapCoimageStrongFactorizations.vocabulary
