import GapLocalFractionModules.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalFractionModules.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalFractionModules "article.tex" using GapLocalFractionModules.Proofs
