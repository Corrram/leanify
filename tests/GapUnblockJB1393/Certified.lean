import GapUnblockJB1393.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1393.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1393 "article.tex" using GapUnblockJB1393.Proofs
