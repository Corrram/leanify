import GapMatroidJC6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatroidJC6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatroidJC6 "article.tex" using GapMatroidJC6.Proofs
