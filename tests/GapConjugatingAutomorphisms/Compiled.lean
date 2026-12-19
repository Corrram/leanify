import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying arrow of a conjugated automorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapConjugatingAutomorphisms/article.tex --lean tests/GapConjugatingAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConjugatingAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConjugatingAutomorphisms "article.tex" "fnv1a64:49d9a65069286bb0" with GapConjugatingAutomorphisms.vocabulary
