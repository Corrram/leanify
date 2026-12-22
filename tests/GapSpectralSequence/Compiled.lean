import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructions in an abelian category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralSequence/article.tex --lean tests/GapSpectralSequence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralSequence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralSequence "article.tex" "fnv1a64:90a9dbaf9a700a23" with GapSpectralSequence.vocabulary
