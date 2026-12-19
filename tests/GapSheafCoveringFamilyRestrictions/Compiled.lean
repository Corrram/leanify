import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The restrictions of a sheaf amalgamation over a covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafCoveringFamilyRestrictions/article.tex --lean tests/GapSheafCoveringFamilyRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafCoveringFamilyRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafCoveringFamilyRestrictions "article.tex" "fnv1a64:40925941dd7aaf97" with GapSheafCoveringFamilyRestrictions.vocabulary
