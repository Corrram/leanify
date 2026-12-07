import GapStructured2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructured2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructured2 "article.tex" using GapStructured2.Proofs
