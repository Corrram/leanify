import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections and restriction of module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafSectionDiagrams/article.tex --lean tests/GapPresheafSectionDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafSectionDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafSectionDiagrams "article.tex" "fnv1a64:375c90cb56ad1ac3" with GapPresheafSectionDiagrams.vocabulary
