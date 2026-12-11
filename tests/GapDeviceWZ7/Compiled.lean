import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about dual spaces, said through the map device (wave 1 of full Mathlib support, checkpoint 4, 2026-12-10): the dual basis of a basis with respect to a nondegenerate bilinear form, the map representing one bilinear form with respect to a nondegenerate one, and the coordinate pairing of two vectors in a basis; each defined only where its forms and bases are what Mathlib asks.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceWZ7/article.tex --lean tests/GapDeviceWZ7/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceWZ7.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceWZ7 "article.tex" "fnv1a64:3f9a58a6567e292b" with GapDeviceWZ7.vocabulary
