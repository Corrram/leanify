import GapPFunJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPFunJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPFunJC1 "article.tex" using GapPFunJC1.Proofs
