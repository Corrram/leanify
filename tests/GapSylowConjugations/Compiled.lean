import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugating Sylow subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapSylowConjugations/article.tex --lean tests/GapSylowConjugations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSylowConjugations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSylowConjugations "article.tex" "fnv1a64:43f93708625aa13f" with GapSylowConjugations.vocabulary
