import GapPFunJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPFunJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPFunJC2 "article.tex" using GapPFunJC2.Proofs
