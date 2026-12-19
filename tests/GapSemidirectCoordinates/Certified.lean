import GapSemidirectCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSemidirectCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSemidirectCoordinates "article.tex" using GapSemidirectCoordinates.Proofs
