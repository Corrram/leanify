import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition under conjugation.
Regenerate the pin with

    lake exe leanify prepare tests/GapConjugateEndomorphisms/article.tex --lean tests/GapConjugateEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConjugateEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConjugateEndomorphisms "article.tex" "fnv1a64:45aba3ea62c4ef93" with GapConjugateEndomorphisms.vocabulary
