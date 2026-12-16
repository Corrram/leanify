import GapMatroidJC4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatroidJC4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatroidJC4 "article.tex" using GapMatroidJC4.Proofs
