import GapOrderGaloisAdjointValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderGaloisAdjointValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderGaloisAdjointValues "article.tex" using GapOrderGaloisAdjointValues.Proofs
