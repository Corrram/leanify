import GapMatroidJC5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatroidJC5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatroidJC5 "article.tex" using GapMatroidJC5.Proofs
