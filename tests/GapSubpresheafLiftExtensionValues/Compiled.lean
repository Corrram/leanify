import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension to the sheafification of a subpresheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubpresheafLiftExtensionValues/article.tex --lean tests/GapSubpresheafLiftExtensionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubpresheafLiftExtensionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubpresheafLiftExtensionValues "article.tex" "fnv1a64:df07f0bed6f747fe" with GapSubpresheafLiftExtensionValues.vocabulary
