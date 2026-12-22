import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classical Lie algebras and congruence of forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassicalLieForms/article.tex --lean tests/GapClassicalLieForms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassicalLieForms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassicalLieForms "article.tex" "fnv1a64:e452835f1451819c" with GapClassicalLieForms.vocabulary
