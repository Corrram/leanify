import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units from coprime representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoprimeResidueUnits/article.tex --lean tests/GapCoprimeResidueUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoprimeResidueUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoprimeResidueUnits "article.tex" "fnv1a64:c8618435d6d978f4" with GapCoprimeResidueUnits.vocabulary
