import GapPartialJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPartialJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPartialJC1 "article.tex" using GapPartialJC1.Proofs
