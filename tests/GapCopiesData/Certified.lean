import GapCopiesData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCopiesData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCopiesData "article.tex" using GapCopiesData.Proofs
