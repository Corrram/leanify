import GapClosedSieveSheaves.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapClosedSieveSheaves.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapClosedSieveSheaves "article.tex" using GapClosedSieveSheaves.Proofs
