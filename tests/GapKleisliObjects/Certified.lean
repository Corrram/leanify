import GapKleisliObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKleisliObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKleisliObjects "article.tex" using GapKleisliObjects.Proofs
