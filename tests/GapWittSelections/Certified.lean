import GapWittSelections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWittSelections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWittSelections "article.tex" using GapWittSelections.Proofs
