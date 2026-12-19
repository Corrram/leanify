import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The limiting multifork of the dense extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverExtensionMultiforks/article.tex --lean tests/GapDenseHypercoverExtensionMultiforks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverExtensionMultiforks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverExtensionMultiforks "article.tex" "fnv1a64:1aaa4efa02ea9d02" with GapDenseHypercoverExtensionMultiforks.vocabulary
