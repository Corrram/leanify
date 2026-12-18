import GapBiproductPresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBiproductPresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBiproductPresentations "article.tex" using GapBiproductPresentations.Proofs
