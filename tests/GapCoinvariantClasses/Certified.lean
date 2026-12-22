import GapCoinvariantClasses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoinvariantClasses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoinvariantClasses "article.tex" using GapCoinvariantClasses.Proofs
