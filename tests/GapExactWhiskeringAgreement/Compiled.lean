import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of the two constructions of the composite of exact functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactWhiskeringAgreement/article.tex --lean tests/GapExactWhiskeringAgreement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactWhiskeringAgreement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactWhiskeringAgreement "article.tex" "fnv1a64:06a3e458996062e3" with GapExactWhiskeringAgreement.vocabulary
