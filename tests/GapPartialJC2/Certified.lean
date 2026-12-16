import GapPartialJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPartialJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPartialJC2 "article.tex" using GapPartialJC2.Proofs
