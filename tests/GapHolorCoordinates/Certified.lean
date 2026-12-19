import GapHolorCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHolorCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHolorCoordinates "article.tex" using GapHolorCoordinates.Proofs
