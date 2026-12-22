import GapAffineCoverRefinements.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAffineCoverRefinements.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAffineCoverRefinements "article.tex" using GapAffineCoverRefinements.Proofs
