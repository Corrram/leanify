import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences and homology of complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexEquivalenceActions/article.tex --lean tests/GapComplexEquivalenceActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexEquivalenceActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexEquivalenceActions "article.tex" "fnv1a64:b7adcd0eccb1686d" with GapComplexEquivalenceActions.vocabulary
