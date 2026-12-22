import GapSymmetricBraidingCancellation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSymmetricBraidingCancellation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSymmetricBraidingCancellation "article.tex" using GapSymmetricBraidingCancellation.Proofs
