import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatible residues of integral sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdicIntegralResidues/article.tex --lean tests/GapAdicIntegralResidues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdicIntegralResidues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdicIntegralResidues "article.tex" "fnv1a64:434fff8d0946874d" with GapAdicIntegralResidues.vocabulary
