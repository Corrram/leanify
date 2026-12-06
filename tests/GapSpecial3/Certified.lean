import GapSpecial3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpecial3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpecial3 "article.tex" using GapSpecial3.Proofs
