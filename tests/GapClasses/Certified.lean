import GapClasses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapClasses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapClasses "article.tex" using GapClasses.Proofs
