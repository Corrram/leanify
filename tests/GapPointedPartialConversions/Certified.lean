import GapPointedPartialConversions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPointedPartialConversions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPointedPartialConversions "article.tex" using GapPointedPartialConversions.Proofs
