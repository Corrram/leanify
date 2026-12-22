import GapLaxModificationLeftWhiskeringValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLaxModificationLeftWhiskeringValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLaxModificationLeftWhiskeringValues "article.tex" using GapLaxModificationLeftWhiskeringValues.Proofs
