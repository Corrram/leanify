import GapStructured1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructured1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructured1 "article.tex" using GapStructured1.Proofs
