import GapColimitPresentationComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapColimitPresentationComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapColimitPresentationComparison "article.tex" using GapColimitPresentationComparison.Proofs
