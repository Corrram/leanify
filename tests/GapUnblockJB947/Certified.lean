import GapUnblockJB947.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB947.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB947 "article.tex" using GapUnblockJB947.Proofs
