import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations of wave 1 that need no device: objects and morphisms built from morphisms of a category (pullbacks, pushouts, kernels, cokernels, images, equalizers, products, coproducts, biproducts), relations and kinds of morphisms, whiskering and tensor products of morphisms; adjectives and relations of measures, measures built from measures, independence, laws and moments.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceY10/article.tex --lean tests/GapDeviceY10/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceY10.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceY10 "article.tex" "fnv1a64:1b4fe78fb74a0621" with GapDeviceY10.vocabulary
