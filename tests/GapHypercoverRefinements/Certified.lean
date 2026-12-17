import GapHypercoverRefinements.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHypercoverRefinements.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHypercoverRefinements "article.tex" using GapHypercoverRefinements.Proofs
