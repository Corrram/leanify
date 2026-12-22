import GapMatroidJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatroidJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatroidJC1 "article.tex" using GapMatroidJC1.Proofs
