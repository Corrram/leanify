import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugation on a normal subgroup.
Regenerate the pin with

    lake exe leanify prepare tests/GapConjugationOnNormalSubgroups/article.tex --lean tests/GapConjugationOnNormalSubgroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConjugationOnNormalSubgroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConjugationOnNormalSubgroups "article.tex" "fnv1a64:a03deb2ddd83c2c3" with GapConjugationOnNormalSubgroups.vocabulary
