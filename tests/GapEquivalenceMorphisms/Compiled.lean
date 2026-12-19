import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphisms of equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalenceMorphisms/article.tex --lean tests/GapEquivalenceMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalenceMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalenceMorphisms "article.tex" "fnv1a64:5cbfd9223f13183b" with GapEquivalenceMorphisms.vocabulary
