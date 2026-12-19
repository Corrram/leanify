import GapOppositeSquareComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeSquareComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeSquareComponents "article.tex" using GapOppositeSquareComponents.Proofs
