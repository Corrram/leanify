import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The zero composite associated to a normal monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalMonoZeroComposite/article.tex --lean tests/GapNormalMonoZeroComposite/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalMonoZeroComposite.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalMonoZeroComposite "article.tex" "fnv1a64:894c18fb79105805" with GapNormalMonoZeroComposite.vocabulary
