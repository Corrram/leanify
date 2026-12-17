import GapOrderedExponentData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderedExponentData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderedExponentData "article.tex" using GapOrderedExponentData.Proofs
