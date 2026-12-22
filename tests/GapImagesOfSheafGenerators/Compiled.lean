import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generating sections under epimorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSheafGenerators/article.tex --lean tests/GapImagesOfSheafGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSheafGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSheafGenerators "article.tex" "fnv1a64:1379dc10b577498c" with GapImagesOfSheafGenerators.vocabulary
