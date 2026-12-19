import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The restriction family of a section in a subpresheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubfunctorSectionFamilyValues/article.tex --lean tests/GapSubfunctorSectionFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubfunctorSectionFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubfunctorSectionFamilyValues "article.tex" "fnv1a64:de8cc6f3d35716da" with GapSubfunctorSectionFamilyValues.vocabulary
