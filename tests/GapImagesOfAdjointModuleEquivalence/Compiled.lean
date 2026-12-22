import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAdjointModuleEquivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAdjointModuleEquivalence/article.tex --lean tests/GapImagesOfAdjointModuleEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAdjointModuleEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAdjointModuleEquivalence "article.tex" "fnv1a64:8b8c428ab30bd1e7" with GapImagesOfAdjointModuleEquivalence.vocabulary
