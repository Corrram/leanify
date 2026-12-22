import GapRestrictedCommaSquare.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedCommaSquare.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedCommaSquare "article.tex" using GapRestrictedCommaSquare.Proofs
