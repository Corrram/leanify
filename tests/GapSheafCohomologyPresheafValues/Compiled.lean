import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presheaf of cohomology of an abelian sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafCohomologyPresheafValues/article.tex --lean tests/GapSheafCohomologyPresheafValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafCohomologyPresheafValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafCohomologyPresheafValues "article.tex" "fnv1a64:f8c89eb21267a9f3" with GapSheafCohomologyPresheafValues.vocabulary
